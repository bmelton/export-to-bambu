# /// script
# requires-python = ">=3.12"
# dependencies = []
#
# [tool.orcaslicer.plugin]
# name = "Export to Bambu"
# description = "Saves a Bambu Studio copy of your project (<name>-bambu.3mf), set to the Bambu Lab printer you pick, ready to open in Bambu Studio or upload to MakerWorld. Not affiliated with or endorsed by Bambu Lab."
# author = "Barry Melton"
# version = "0.4.3"
# ///
"""Export to Bambu: an OrcaSlicer plugin that saves a Bambu Studio copy of the project.

Saving goose.3mf writes goose-bambu.3mf beside it, set to a Bambu Lab printer, ready to open in Bambu Studio or
to upload to MakerWorld. Not affiliated with or endorsed by Bambu Lab.

How the copy is made:
- Settings start from Bambu Studio's own system presets: the printer you picked, the nearest process and a
  matching filament for each of yours. What the project marks as changed from its own presets is then put back.
- Models are copied as they are. Objects move so that each stays on its plate on the new bed.

The presets and the setting definitions are in the table near the end of this file. tools/update_tables.py writes
it from Bambu Studio and OrcaSlicer, which are both AGPL-3.0.

Copyright (C) 2026 Barry Melton. Licensed under the GNU Affero General Public License, version 3: see LICENSE.
"""
import base64
import functools
import html
import io
import itertools
import json
import lzma
import math
import os
import re
import sys
import threading
import time
import zipfile
import xml.etree.ElementTree as ET

try:
    import orca
except ImportError:  # the command line and the tests run without OrcaSlicer
    orca = None

PLUGIN_VERSION = "0.4.3"
SUFFIX = "-bambu"
MODEL = "3D/3dmodel.model"
SETTINGS = "Metadata/project_settings.config"
PARTS = "Metadata/model_settings.config"
SLICE_INFO = "Metadata/slice_info.config"
# smallest first: "auto" takes the first one every plate fits on
AUTO_ORDER = ["Bambu Lab A1 mini", "Bambu Lab A1", "Bambu Lab A2L", "Bambu Lab H2S", "Bambu Lab H2D"]
# what a project holds for the printer it was made on: its own presets, and G-code if it was saved sliced
STALE = re.compile(r"Metadata/((process|filament|machine)_settings_\d+\.config|plate_\d+\.gcode(\.md5)?)$")
# settings that stay Bambu's whatever the project says: G-code is written for one firmware, the rest names presets
NOT_CARRIED = re.compile(r"_gcode$|^compatible_|_settings_id$|_extruder_variant$|_extruder_id$"
                         r"|^(filename_format|post_process|inherits|filament_type)$")
OPTIONS = {"process": "print", "filament": "filament", "machine": "machine"}  # preset folder: its list in the tables
# ponytail: the tower's depth is only known after slicing. TOWER is a square that holds a default one
# (35 mm wide plus brim) with room around it; raise it if big purge volumes still collide.
TOWER = 60  # mm square kept free for the prime tower of a multi-colour plate
INSET = 10  # mm from that square's front left corner to the tower's


# --- small helpers ---

def listed(value):
    """A setting as a list. Settings files hold either one string or a list of strings."""
    return value if isinstance(value, list) else [] if value is None else [value]


def sized(values, n, default):
    """`values` with exactly n entries, resized the way Bambu Studio does it: cut, or padded with the first."""
    values = listed(values)
    return (values + [values[0] if values else default] * n)[:n]


def number(text, default):
    try:
        return float(text)
    except (TypeError, ValueError):
        return default


def slot(values, i=None):
    """One entry of a [process, filament 1..n, printer] list; i is the filament, None the process."""
    values = listed(values)
    if i is None:
        return values[0] if values else ""
    return values[1 + i] if 1 + i < len(values) - 1 else ""


# --- Bambu Studio's presets and setting definitions ---

@functools.lru_cache(None)
def tables():
    return json.loads(lzma.decompress(base64.b64decode(_TABLES)))


@functools.lru_cache(None)
def preset(kind, name):
    """A system preset with all it inherits: its parent, then what it includes, then its own. Do not change it."""
    raw = tables()["presets"][kind][name]
    full = dict(preset(kind, raw["inherits"])) if raw.get("inherits") else {}
    for other in listed(raw.get("include")):
        # ponytail: takes the include whole. Bambu Studio leaves out its values that equal the built-in default;
        # the included templates only hold per-nozzle values, so both give the same.
        full.update(preset(kind, other))
    full.update(raw)
    return full


@functools.lru_cache(None)
def allowed(kind):
    return frozenset(tables()[OPTIONS[kind]])


def settings_of(kind, name):
    """A fresh copy of the settings Bambu Studio keeps from a system preset (it drops what is not of that kind)."""
    return {k: v for k, v in preset(kind, name).items() if k in allowed(kind)}


@functools.lru_cache(None)
def compatible(kind, printer):
    """The presets of a kind that Bambu Studio offers for a printer preset, sorted."""
    return sorted(name for name, raw in tables()["presets"][kind].items()
                  if raw.get("instantiation") == "true" and printer in listed(preset(kind, name).get("compatible_printers")))


@functools.lru_cache(None)
def printers():
    """{printer model: {nozzle size: preset name}} for every Bambu Lab printer."""
    found = {}
    for name, raw in tables()["presets"]["machine"].items():
        full = preset("machine", name)
        if raw.get("instantiation") == "true" and full.get("printer_model"):
            nozzle = "%g" % number((listed(full.get("nozzle_diameter")) or [None])[0], 0.4)
            found.setdefault(full["printer_model"], {})[nozzle] = name
    return found


def type_of(key):
    """Bambu Studio's type of a setting ("Float", "Floats", "Enum", ...). filament_<x> overrides are typed like <x>."""
    types = tables()["types"]
    return types.get(key) or types.get(key.removeprefix("filament_"), "String")


def bambu_value(key, value, nozzle):
    """One value from the Orca project as Bambu Studio reads `key`, or None when Bambu Studio cannot hold it."""
    t = tables()
    kind = type_of(key).rstrip("s")
    value = t["enum_map"].get(key, {}).get(value, value)
    if value == "nil" or kind in ("String", "Point", "Point3", "PointsGroup"):
        return value
    if kind == "Enum":
        return value if value in t["enums"].get(key, [value]) else None
    if kind == "Bool":
        return "0" if value.lower() in ("", "0", "false", "off", "none", "disabled") else "1"
    percent = value.endswith("%")
    amount = number(value.rstrip("%"), None)
    if amount is None:
        return None
    if kind == "Int":
        return None if percent else str(round(amount))
    if kind == "Percent":
        return value if percent else None
    if kind == "Float" and percent:
        # Orca takes a line width as a share of the nozzle, Bambu Studio only in mm
        return "%g" % (nozzle * amount / 100) if key.endswith("line_width") else None
    return value


# --- choosing the Bambu presets ---

def bed_of(cfg):
    """(min x, min y, max x, max y, height) of a printer's printable volume."""
    pts = [[float(n) for n in p.split("x")] for p in listed(cfg.get("printable_area"))] or [[0, 0], [256, 256]]
    xs, ys = [p[0] for p in pts], [p[1] for p in pts]
    return min(xs), min(ys), max(xs), max(ys), number((listed(cfg.get("printable_height")) or [None])[0], 256) or 256


def pick_printer(src, want, boxes, towered, log):
    """The printer preset to export as. `want` is a printer model; anything else means choose for me.

    towered: the plates print a prime tower, so "choose for me" also needs room for it beside each plate.
    """
    known = printers()

    def fits(model, tower=False):
        x0, y0, x1, y1, h = bed_of(preset("machine", next(iter(known[model].values()))))
        # ponytail: outer bed only. Ignores bed_exclude_area and the per-nozzle reach of the dual-nozzle printers;
        # check extruder_printable_area here if near-full-bed plates get picked wrong.
        return all(b is None or (b[3] - b[0] <= x1 - x0 and b[4] - b[1] <= y1 - y0 and b[5] - b[2] <= h and (
            not tower or b[3] - b[0] + TOWER <= x1 - x0 or b[4] - b[1] + TOWER <= y1 - y0)) for _, b in boxes)

    if want not in known:
        if want != "auto":
            log("warn", "%s is not a Bambu Lab printer: choosing one instead." % want)
        own = src.get("printer_model")
        want = own if own in known else next((m for m in AUTO_ORDER if fits(m, towered)), AUTO_ORDER[-1])
    if not fits(want):
        log("warn", "At least one plate is larger than the %s can print." % want)
    nozzle = "%g" % number((listed(src.get("nozzle_diameter")) or [None])[0], 0.4)
    if nozzle not in known[want]:
        log("warn", "The %s has no %s mm nozzle preset: using 0.4 mm." % (want, nozzle))
    return known[want].get(nozzle) or known[want]["0.4"]


def pick_process(src, printer):
    """The project's own process when the printer has it, else the one nearest in layer height."""
    names = compatible("process", printer)
    for own in (src.get("print_settings_id"), slot(src.get("inherits_group"))):
        if own in names:
            return own
    layer = number(src.get("layer_height"), 0.2)
    return min(names, key=lambda n: (round(abs(number(preset("process", n).get("layer_height"), 0.2) - layer), 6),
                                     "Standard" not in n, n))


def pick_filament(own, material, hot, printer, log):
    """A Bambu filament preset for one of the project's: `own` are its preset names, `material` its filament_type,
    `hot` its nozzle temperature."""
    names = compatible("filament", printer)
    for name in own:
        if name in names:
            return name
    by_stem = {}  # "Generic PLA @BBL A1" is the "Generic PLA" of the A1
    for name in names:
        by_stem.setdefault(name.split(" @")[0], name)
    plain = re.split(r"[^A-Za-z]", material)[0]  # PLA+ and the like
    for stem in [n.split(" @")[0] for n in own if n] + ["Generic " + material, "Generic " + plain]:
        if stem in by_stem:
            return by_stem[stem]
    first = lambda name, key: (listed(preset("filament", name).get(key)) or [""])[0]
    generic = [n for n in names if n.startswith("Generic ")] or names
    for name in generic:
        if first(name, "filament_type") == material:
            return name
    # this printer has no preset of the material: a relative of it (PA-CF for PA), else the one printed nearest as
    # hot that is not a support material (many share a temperature: then PLA, the plainest)
    # ponytail: temperature is the only likeness measured. Add bed temperature or a table if it picks badly.
    name = min(generic, key=lambda n: (re.split(r"[^A-Za-z]", first(n, "filament_type"))[0] != plain,
                                       first(n, "filament_is_support") == "1",
                                       abs(number(first(n, "nozzle_temperature"), 220) - hot),
                                       n != by_stem.get("Generic PLA")))
    log("warn", "Bambu Studio has no %s preset for this printer: using %s, the nearest. Check its temperatures."
        % (material or "matching", name.split(" @")[0]))
    return name


# --- settings ---

def carry(kind, base, changed, pick, nozzle, log, who):
    """Put the settings a project changed back on a Bambu preset.

    `base` is changed in place. `pick(name)` gives the project's value. Returns the names that now differ from
    the preset: Bambu Studio's window keeps only the values listed as different.
    """
    t = tables()
    differ, lost = [], []
    for old in dict.fromkeys(changed):
        key, value = t["renames"].get(old, old), pick(old)
        if value is None or NOT_CARRIED.search(key):
            continue
        new = bambu_value(key, str(value), nozzle) if key in allowed(kind) else None
        if new is None:
            lost.append(old)
            continue
        if type_of(key).endswith("s"):
            # one value per nozzle type where the preset has that, else as many as the preset already holds
            per_nozzle = len(listed(base.get(OPTIONS[kind] + "_extruder_variant"))) if key in t["variant"] else 1
            new = [new] * (len(base[key]) if isinstance(base.get(key), list) and base[key] else per_nozzle or 1)
        if base.get(key) != new:
            base[key] = new
            differ.append(key)
    if lost:
        log("detail", "%s: Bambu Studio has no equivalent for %s" % (who, ", ".join(lost)))
    if differ:
        log("detail", "%s: kept your %s" % (who, ", ".join(differ)))
    return sorted(differ)


def bambu_settings(src, printer, log):
    """Bambu Studio's project settings for `printer`, with what the Orca project `src` changed. Returns (cfg, info)."""
    t = tables()
    machine = settings_of("machine", printer)
    nozzles = len(listed(machine.get("nozzle_diameter"))) or 1
    nozzle = number(listed(machine.get("nozzle_diameter"))[0], 0.4)
    # ponytail: no clamping to Bambu's limits and no diff of our own. A project that lists nothing as changed
    # carries nothing; compare whole configs if that turns out to lose settings.
    changed = listed(src.get("different_settings_to_system"))
    names = listed(src.get("filament_settings_id")) or [""]
    count = len(names)
    materials = sized(src.get("filament_type"), count, "PLA")

    process_name = pick_process(src, printer)
    process = settings_of("process", process_name)
    log("info", "Process: %s" % process_name)
    first = lambda key: (listed(src.get(key)) or [None])[0]
    differ = [carry("process", process, slot(changed).split(";") + ["layer_height"], first, nozzle, log, "Process")]
    if (number(str(process.get("sparse_infill_density")).rstrip("%"), 0) == 100
            and process.get("sparse_infill_pattern") not in t["enums"]["top_surface_pattern"]):
        # Bambu Studio refuses solid infill in a pattern that cannot be solid; its window switches to this one
        process["sparse_infill_pattern"] = "zig-zag"
        differ[0] = sorted({*differ[0], "sparse_infill_pattern"})

    index = listed(src.get("filament_self_index"))
    filaments = []
    for i, own in enumerate(names):
        hot = number(sized(src.get("nozzle_temperature"), count, None)[i], 220)
        name = pick_filament([own, slot(src.get("inherits_group"), i)], materials[i], hot, printer, log)
        log("info", "Filament %d: %s%s" % (i + 1, name, " (was %s)" % own if own and own != name else ""))

        def mine(key, i=i):
            values = listed(src.get(key))
            at = index.index(str(i + 1)) if len(values) == len(index) and str(i + 1) in index else i
            return values[at if at < len(values) else 0] if values else None

        filament = settings_of("filament", name)
        differ.append(carry("filament", filament, slot(changed, i).split(";"), mine, nozzle, log, "Filament %d" % (i + 1)))
        filaments.append((name, filament))

    # one project config, joined as Bambu Studio joins it: single values from the first filament, lists end to end
    cfg = {**process, **machine}
    for key in dict.fromkeys(k for _, f in filaments for k in f):
        values = [f.get(key) for _, f in filaments]
        given = next(v for v in values if v is not None)
        if isinstance(given, list):
            spare = [t["defaults"].get(key, given[0] if given else "")]  # a preset without it has the default
            cfg[key] = [x for v in values for x in (spare if v is None else v)]
        else:
            cfg[key] = given
    for key in ("compatible_prints", "compatible_prints_condition", "compatible_printers",
                "compatible_printers_condition", "inherits", "filament_map_2"):
        cfg.pop(key, None)

    matrix = listed(src.get("flush_volumes_matrix"))
    if len(matrix) < count * count or len(matrix) % (count * count):
        matrix = ["0" if a == b else "280" for a in range(count) for b in range(count)]
    bed = src.get("curr_bed_type")
    cfg.update({
        "name": "project_settings", "from": "project", "version": t["version"],
        "printer_settings_id": printer, "print_settings_id": process_name,
        "filament_settings_id": [name for name, _ in filaments],
        "filament_ids": [preset("filament", name).get("filament_id", "") for name, _ in filaments],
        "filament_self_index": [str(i + 1) for i, (_, f) in enumerate(filaments)
                                for _ in listed(f.get("filament_extruder_variant")) or [0]],
        "print_compatible_printers": listed(preset("process", process_name).get("compatible_printers")),
        # ponytail: the printer is always Bambu's preset as is, so a Bambu project loses its printer overrides
        "different_settings_to_system": [";".join(d) for d in differ] + [""],
        "inherits_group": [""] * (count + 2),
        "filament_colour": sized(src.get("filament_colour"), count, "#FFFFFF"),
        "filament_map": ["1"] * count,
        "flush_volumes_vector": sized(src.get("flush_volumes_vector"), 2 * count, "140"),
        "flush_volumes_matrix": matrix[:count * count] * nozzles,  # the first nozzle's table, for every nozzle
        "flush_multiplier": sized(src.get("flush_multiplier"), nozzles, "1"),
        "curr_bed_type": bed if bed in t["enums"]["curr_bed_type"] else "Textured PEI Plate",
    })
    # what the project, not a filament preset, holds for each filament: its colours, and whether it is mixed from
    # others (both slicers write that the same way, and mixed filaments come after the ones they are mixed from)
    for key in src:
        if (key in ("filament_colour_type", "filament_multi_colour", "filament_is_mixed")
                or key.startswith("filament_mixed_") and key in t["types"]) and src[key]:
            cfg[key] = sized(src[key], count, "")
    if machine.get("default_nozzle_volume_type"):
        cfg["nozzle_volume_type"] = machine["default_nozzle_volume_type"]
    for key in ("wipe_tower_x", "wipe_tower_y"):  # move_items places the tower when the bed changes
        if src.get(key):
            cfg[key] = listed(src[key])
    return cfg, {"printer": printer, "process": process_name, "filaments": [name for name, _ in filaments]}


# --- models and plates ---

def tag(el):
    return el.tag.rsplit("}", 1)[-1]


def named(root, name):
    """Every element called `name` under root, whatever its namespace."""
    return [el for el in root.iter() if tag(el) == name]


def attr(el, name):
    """An attribute by its plain name (path for p:path)."""
    return next((v for k, v in el.attrib.items() if k.rsplit("}", 1)[-1] == name), None)


def meta(el, key):
    """The value of <metadata key=... value=...> directly under el."""
    return next((m.get("value") for m in el if m.get("key") == key), None)


def matrix_of(text):
    return [float(n) for n in text.split()] if text else None


def through(m, p):
    """Point p through a 3MF transform: 12 numbers, three rows of rotation then the offset. None moves nothing."""
    if not m or len(m) != 12:
        return p
    x, y, z = p
    return (x * m[0] + y * m[3] + z * m[6] + m[9], x * m[1] + y * m[4] + z * m[7] + m[10],
            x * m[2] + y * m[5] + z * m[8] + m[11])


VERTEX = re.compile(r'<vertex\s+x="([^"]+)"\s+y="([^"]+)"\s+z="([^"]+)"')


def scan_meshes(text):
    """{object id: (vertices, triangle count)} of the meshes written in one .model file.

    ponytail: a regex over the slicers' own output and every vertex kept in memory, which is seconds and a few
    hundred MB for million-triangle projects. Stream it with ET.iterparse if that gets in the way.
    """
    return {m.group(1): ([tuple(map(float, v)) for v in VERTEX.findall(m.group(2))], m.group(2).count("<triangle "))
            for m in re.finditer(r'<object\b[^>]*?\bid="(\d+)"[^>]*>(.*?)</object>', text, re.S)}


def layout(model, parts):
    """What the project holds, from its main model file and model_settings.config.

    objects: {object id: [(mesh file, or None for the main file; id in that file; transform)]}
    items:   [(object id, transform)] in build order
    plates:  for each plate, the indexes of its items
    """
    objects = {o.get("id"): [(attr(c, "path"), c.get("objectid"), matrix_of(c.get("transform")))
                             for c in named(o, "component")] or [(None, o.get("id"), None)]
               for o in named(model, "object")}
    items = [(i.get("objectid"), matrix_of(i.get("transform"))) for i in named(model, "item")]
    plates = []
    for plate in named(parts, "plate"):
        on = []
        for instance in named(plate, "model_instance"):
            same = [n for n, (oid, _) in enumerate(items) if oid == meta(instance, "object_id")]
            which = int(number(meta(instance, "instance_id"), 0))
            if same:
                on.append(same[which] if which < len(same) else same[0])
        plates.append(on)
    # ponytail: objects left beside the plates are on no plate and are not moved
    return objects, items, plates or [list(range(len(items)))]


def plate_boxes(objects, items, plates, skip, mesh):
    """For each plate (its item indexes, [x0, y0, z0, x1, y1, z1] around its printable parts, or None if empty)."""
    boxes = []
    for plate in plates:
        lo, hi = [math.inf] * 3, [-math.inf] * 3
        for n in plate:
            oid, placed = items[n]
            for path, part, inner in objects.get(oid, []):
                if (oid, part) in skip:
                    continue
                for p in mesh(path).get(part, ((), 0))[0]:
                    p = through(placed, through(inner, p))
                    for a in range(3):
                        if p[a] < lo[a]:
                            lo[a] = p[a]
                        if p[a] > hi[a]:
                            hi[a] = p[a]
        boxes.append((plate, lo + hi if lo[0] <= hi[0] else None))
    return boxes


def tower_spot(lo, hi, bed, wanted):
    """Front left corner of a free TOWER square on `bed` beside the box lo..hi: `wanted` if free, else the first
    free one of the edges' middles and the corners. None when there is none."""
    xs, ys = (bed[2] - TOWER, bed[0], (bed[0] + bed[2] - TOWER) / 2), ((bed[1] + bed[3] - TOWER) / 2, bed[3] - TOWER, bed[1])
    for x, y in [wanted, *((x, y) for y in ys for x in xs)]:
        inside = bed[0] <= x <= bed[2] - TOWER and bed[1] <= y <= bed[3] - TOWER
        if inside and not (x < hi[0] and x + TOWER > lo[0] and y < hi[1] and y + TOWER > lo[1]):
            return x, y
    return None


def move_items(xml, boxes, src, dst, towers, log):
    """Move every plate's objects from the old bed's plate grid to the new bed's, and place each plate's prime tower.

    Plates sit in a grid whose step is 1.2 beds. towers: each plate's tower on the old bed (its front left corner),
    or None when the project prints no tower. Returns (xml, how far each plate's objects moved on their bed,
    each plate's tower on the new bed).
    """
    cols = math.ceil(math.sqrt(len(boxes) or 1))
    centre = [(dst[a] + dst[a + 2] - src[a] - src[a + 2]) / 2 for a in (0, 1)]
    shift, moved, placed = {}, [], []
    for n, (idx, box) in enumerate(boxes):
        col, row = n % cols, n // cols
        d, on_bed, to = [], [], []
        for a, grid in ((0, col), (1, -row)):  # x then y
            to.append(grid * (dst[a + 2] - dst[a]) * 1.2)
            frm = grid * (src[a + 2] - src[a]) * 1.2
            v = to[a] - frm + centre[a]
            if box and (box[a] + v < to[a] + dst[a] or box[a + 3] + v > to[a] + dst[a + 2]):
                v = to[a] + (dst[a] + dst[a + 2]) / 2 - (box[a] + box[a + 3]) / 2  # would hang off the bed: centre it
            d.append(v)
            on_bed.append(v - to[a] + frm)
        if towers:
            # the tower moves with the bed centre, like the objects; when that lands it on them it goes where
            # there is room, and when there is none the objects move toward the front left just enough to make some
            wanted = [towers[min(n, len(towers) - 1)][a] + centre[a] - INSET for a in (0, 1)]
            spot = wanted
            if box:
                lo, hi = [box[a] + d[a] - to[a] for a in (0, 1)], [box[a + 3] + d[a] - to[a] for a in (0, 1)]
                spot = tower_spot(lo, hi, dst, wanted)
                for a in (0, 1):
                    if spot is None and hi[a] - lo[a] + TOWER <= dst[a + 2] - dst[a]:
                        push = dst[a + 2] - TOWER - hi[a]  # just far enough
                        d[a], on_bed[a], lo[a], hi[a] = d[a] + push, on_bed[a] + push, lo[a] + push, hi[a] + push
                        spot = tower_spot(lo, hi, dst, wanted)
                if spot is None:
                    log("warn", "Plate %d has no room for the prime tower: move it in Bambu Studio." % (n + 1))
                    spot = wanted
            placed.append([spot[a] + INSET for a in (0, 1)])
        moved.append(on_bed)
        for i in idx:
            shift[i] = d

    number_of = itertools.count()

    def place(item):
        d = shift.get(next(number_of))

        def add(m):
            v = m.group(2).split()
            if not d or len(v) != 12:
                return m.group(0)
            v[9], v[10] = "%.9g" % (float(v[9]) + d[0]), "%.9g" % (float(v[10]) + d[1])
            return m.group(1) + " ".join(v) + '"'
        return re.sub(r'(\btransform=")([^"]*)"', add, item.group(0))
    return re.sub(r"<item\b[^>]*>", place, xml), moved, placed


def repoint(xml, renamed):
    """Make path="..." and Target="..." follow the mesh files to their new names."""
    def swap(m):
        new = renamed.get(html.unescape(m.group(2)).lstrip("/"))
        return m.group(1) + ("/" + new if new else m.group(2)) + '"'
    return re.sub(r'(\b(?:path|Target)=")([^"]*)"', swap, xml)


def set_meta(xml, name, value, keep=False):
    """Set <metadata name=...> of a model file, adding it when it is not there. `keep` leaves one that has a value."""
    line = '<metadata name="%s">%s</metadata>' % (name, html.escape(value, quote=False))
    out, n = re.subn(r'<metadata name="%s"(?:>([^<]*)</metadata>|\s*/>)' % re.escape(name),
                     lambda m: m.group(0) if keep and m.group(1) else line, xml, count=1)
    return out if n else xml.replace("<resources", line + "\n <resources", 1)


def bambu_parts(parts, faces, process, nozzle, log):
    """model_settings.config the way Bambu Studio writes it. Changes `parts` in place."""
    t = tables()
    for obj in named(parts, "object"):
        obj.attrib.pop("auto_drop", None)
        for el in [obj] + named(obj, "part"):  # settings set on an object or on one of its parts
            for m in [m for m in el if tag(m) == "metadata" and m.get("key")]:
                key = t["renames"].get(m.get("key"), m.get("key"))
                if key not in allowed("process") or NOT_CARRIED.search(key):
                    continue  # not a setting, or one Bambu Studio does not know and skips
                several = type_of(key).endswith("s")
                value = m.get("value") or ""
                new = bambu_value(key, value.split(",")[0] if several else value, nozzle)
                if new is None:
                    log("detail", "Object setting %s: Bambu Studio has no equivalent, removed" % m.get("key"))
                    el.remove(m)
                    continue
                m.set("key", key)
                m.set("value", ",".join([new] * (len(listed(process.get(key))) or 1)) if several else new)
        total = 0
        for part in named(obj, "part"):
            count = faces.get((obj.get("id"), part.get("id")))
            if count is not None:
                total += count
                for stat in named(part, "mesh_stat"):
                    stat.set("face_count", str(count))
        if not any(m.get("face_count") for m in obj):
            first = ET.Element("metadata", {"face_count": str(total)})
            first.tail = obj.text
            obj.insert(0, first)
    for plate in named(parts, "plate"):
        for m in list(plate):
            # which nozzle prints which filament: the old printer's answer, Bambu Studio works out its own
            if m.get("key") in ("filament_map_mode", "filament_maps", "filament_volume_maps"):
                plate.remove(m)


def shift_plate(body, d):
    """A plate_N.json with its boxes moved by d = (x, y)."""
    plate = json.loads(body)
    move = lambda box: [round(v + d[i % 2], 6) for i, v in enumerate(box)] if len(box) == 4 else box
    if isinstance(plate.get("bbox_all"), list):
        plate["bbox_all"] = move(plate["bbox_all"])
    for obj in plate.get("bbox_objects") or []:
        if isinstance(obj.get("bbox"), list):
            obj["bbox"] = move(obj["bbox"])
    return json.dumps(plate, separators=(",", ":")).encode()


def real_name(entry):
    """A zip entry's name. zipfile reads the names stored without the UTF-8 flag as cp437."""
    if not entry.flag_bits & 0x800:
        try:
            return entry.filename.encode("cp437").decode("utf-8")
        except UnicodeError:
            pass
    return entry.filename


# --- the conversion ---

def convert_bytes(data, options=None):
    """An Orca project (the bytes of a .3mf) as a Bambu Studio one.

    options: target_printer (a printer model, or "auto"), designer, designer_user_id, bambu_studio_version (the
    release the copy says it was saved by, like 02.09.00.89; empty for the one the presets are from).
    Returns (bytes, [(level, message)], info); level is "info", "warn" or "detail".
    """
    opt = {"target_printer": "auto", "designer": "", "designer_user_id": "", "bambu_studio_version": "", **(options or {})}
    lines = []
    log = lambda level, text: lines.append((level, text))
    zin = zipfile.ZipFile(io.BytesIO(data))
    entries = {real_name(e): e for e in zin.infolist() if not e.is_dir()}
    if MODEL not in entries:
        raise ValueError("not a 3MF project: it has no " + MODEL)
    src = json.loads(zin.read(entries[SETTINGS])) if SETTINGS in entries else {}
    version = str(opt["bambu_studio_version"] or "").strip() or tables()["version"]
    if not re.fullmatch(r"\d\d(\.\d\d){3}", version):
        log("warn", "%s is not a Bambu Studio version (like 02.09.00.89): using %s." % (version, tables()["version"]))
        version = tables()["version"]

    # mesh files get the names Bambu Studio gives them, and what points at them follows
    renamed = {name: "3D/Objects/object_%d.model" % n for n, name in enumerate(
        (name for name in entries if re.match(r"3D/Objects/.+\.model$", name, re.I)), 1)}
    scanned = {}

    def mesh(path):
        name = MODEL if path is None else path.lstrip("/")
        if name not in scanned:
            scanned[name] = scan_meshes(zin.read(entries[name]).decode("utf-8", "replace")) if name in entries else {}
        return scanned[name]

    model = ET.fromstring(zin.read(entries[MODEL]))
    parts = ET.fromstring(zin.read(entries[PARTS])) if PARTS in entries else ET.Element("config")
    objects, items, plates = layout(model, parts)
    skip = {(o.get("id"), p.get("id")) for o in named(parts, "object") for p in named(o, "part")
            if p.get("subtype", "normal_part") != "normal_part"}  # modifiers, blockers: they print nothing
    boxes = plate_boxes(objects, items, plates, skip, mesh)

    # ponytail: counts the project's filaments, not each plate's; a one-colour plate of a two-colour
    # project gets room for a tower it will not print
    towered = len(listed(src.get("filament_settings_id"))) > 1 and str(src.get("enable_prime_tower", "1")) != "0"
    printer = pick_printer(src, opt["target_printer"], boxes, towered, log)
    log("info", "Printer: %s%s" % (printer, " (was %s)" % src["printer_settings_id"]
                                   if src.get("printer_settings_id") not in (None, printer) else ""))
    cfg, info = bambu_settings(src, printer, log)
    cfg["version"] = version

    xml = zin.read(entries[MODEL]).decode("utf-8")
    xml = re.sub(r'\s*<metadata name="OrcaSlicer">[^<]*</metadata>', "", xml)
    xml = set_meta(xml, "Application", "BambuStudio-" + version)
    for name, value in (("Designer", opt["designer"]), ("DesignerUserId", opt["designer_user_id"])):
        if value:
            xml = set_meta(xml, name, str(value))
    # the rest of the header Bambu Studio's own save writes (bbs_3mf.cpp), which MakerWorld may look for:
    # the format version, both dates, and the model and profile fields, empty when the project has none
    today = time.strftime("%Y-%m-%d", time.gmtime())
    xml = set_meta(set_meta(xml, "BambuStudio:3mfVersion", "1"), "ModificationDate", today)
    for name in ("CreationDate", "Title", "Designer", "DesignerUserId", "DesignerCover", "Description", "Copyright",
                 "License", "Origin", "ProfileTitle", "ProfileCover", "ProfileDescription"):
        xml = set_meta(xml, name, today if name == "CreationDate" else "", keep=True)
    xml, moved = repoint(xml, renamed), []
    old_bed, new_bed = bed_of(src), bed_of(cfg)
    if old_bed[:4] != new_bed[:4]:
        # a project that names no spot gets the back right corner
        xs, ys = (listed(src.get(k)) or [old_bed[n + 2] - TOWER + INSET] for n, k in enumerate(("wipe_tower_x", "wipe_tower_y")))
        towers = towered and [(number(x, 0), number(y, 0)) for x, y in zip(xs, ys)]
        xml, moved, placed = move_items(xml, boxes, old_bed, new_bed, towers, log)
        if placed:
            cfg["wipe_tower_x"], cfg["wipe_tower_y"] = (["%g" % p[a] for p in placed] for a in (0, 1))

    faces = {(oid, part): mesh(path).get(part, ((), 0))[1] for oid, held in objects.items() for path, part, _ in held}
    bambu_parts(parts, faces, cfg, number(listed(cfg.get("nozzle_diameter"))[0], 0.4), log)

    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as zout:
        def put(name, body, date=(1980, 1, 1, 0, 0, 0)):
            zout.writestr(zipfile.ZipInfo(name, date), body, zipfile.ZIP_DEFLATED)

        for name, entry in entries.items():
            if STALE.match(name):
                continue
            body = zin.read(entry)
            plate = re.match(r"Metadata/plate_(\d+)\.json$", name)
            if name == MODEL:
                body = xml.encode("utf-8")
            elif name == SETTINGS:
                body = json.dumps(cfg, indent=4, sort_keys=True).encode("utf-8")
            elif name == PARTS:
                body = ('<?xml version="1.0" encoding="UTF-8"?>\n' + ET.tostring(parts, encoding="unicode")).encode("utf-8")
            elif name == SLICE_INFO:
                text = re.sub(r'\s*<header_item key="OrcaSlicer-Version"[^>]*/>', "", body.decode("utf-8"))
                body = re.sub(r'(<header_item key="X-BBL-Client-Version" value=")[^"]*',
                              lambda m: m.group(1) + version, text).encode("utf-8")
            elif name.endswith(".rels"):
                body = repoint(body.decode("utf-8"), renamed).encode("utf-8")
            elif plate and int(plate.group(1)) <= len(moved):
                body = shift_plate(body, moved[int(plate.group(1)) - 1])
            put(renamed.get(name, name), body, entry.date_time)
        if SETTINGS not in entries:
            put(SETTINGS, json.dumps(cfg, indent=4, sort_keys=True))
    return out.getvalue(), lines, info


def output_path_for(project):
    """goose.3mf -> goose-bambu.3mf, beside it."""
    return os.path.splitext(project)[0] + SUFFIX + ".3mf"


def copy_is_stale(project, copy):
    return not os.path.isfile(copy) or os.path.getmtime(copy) < os.path.getmtime(project)


def convert_file(project, copy=None, options=None):
    """Convert a project file and write its copy. Returns (the copy's path, [(level, message)], info)."""
    copy = copy or output_path_for(project)
    with open(project, "rb") as f:
        converted, lines, info = convert_bytes(f.read(), options)
    tmp = copy + ".tmp"  # written beside it and swapped in, so a failed write leaves the last good copy
    try:
        with open(tmp, "wb") as f:
            f.write(converted)
        os.replace(tmp, copy)
    except BaseException:
        if os.path.exists(tmp):
            os.remove(tmp)
        raise
    return copy, lines, info


# --- the tab in OrcaSlicer ---

LOGO_SVG = '<svg xmlns="http://www.w3.org/2000/svg" width="64" height="64" viewBox="0 0 256 256"><title>Export to Bambu</title><rect width="256" height="256" rx="58" fill="#FF8FB1"/><g transform="translate(0 4) rotate(-8 128 124)"><g stroke="#1f1a17" stroke-width="7" stroke-linejoin="round" stroke-linecap="round"><rect x="40" y="62" width="176" height="124" rx="18" fill="#ffffff"/><path d="M40 104 V80 A18 18 0 0 1 58 62 H198 A18 18 0 0 1 216 80 V104 Z" fill="#FF5A4E"/><path d="M66 152 C80 126 88 170 102 146 C112 128 122 168 136 146 C148 128 158 164 176 138" fill="none" stroke-width="6"/></g><rect x="84" y="78" width="88" height="10" rx="5" fill="#ffffff"/><path d="M60 168 H196" stroke="#D8D2CC" stroke-width="4" stroke-linecap="round"/></g></svg>'

PAGE_HTML = r"""<!doctype html><html><head><meta charset="utf-8"><style>
body{margin:0;padding:20px 24px;background:var(--orca-bg,#1b1b1b);color:var(--orca-fg,#eee);font:14px var(--orca-font,system-ui);max-width:720px}
.head{display:flex;gap:14px;align-items:center;margin-bottom:18px}
.head svg{width:48px;height:48px;flex:none}
h1{font-size:18px;margin:0 0 2px}
.muted{color:var(--orca-muted,#888);margin:0}
section{border-top:1px solid var(--orca-border,#333);padding:14px 0}
label{display:flex;gap:10px;align-items:center;margin:8px 0}
label span{width:190px;flex:none}
input[type=text],select{flex:1;box-sizing:border-box;padding:6px 8px;background:transparent;color:inherit;border:1px solid var(--orca-border,#444);border-radius:6px;font:inherit}
select option{color:#000}
button{background:#0e7c66;color:#fff;border:0;border-radius:6px;padding:8px 16px;font:inherit;cursor:pointer}
button:disabled{opacity:.4;cursor:default}
#project{word-break:break-all;margin-bottom:10px}
#status{margin-left:10px}
#status.bad{color:#e5534b}
pre{white-space:pre-wrap;word-break:break-word;color:var(--orca-muted,#888);font-size:12px;margin:0}
</style></head><body>
<div class="head">__LOGO__<div><h1>Export to Bambu</h1>
<p class="muted">Saves a Bambu Studio copy of your project next to it, set to a Bambu Lab printer and ready for MakerWorld.</p></div></div>
__TAB__<section>
<label><input type="checkbox" id="convert_on_save"> Convert every time the project is saved</label>
<label><span>Export as</span><select id="target_printer">__PRINTERS__</select></label>
<label><span>MakerWorld user ID</span><input type="text" id="makerworld_user_id" placeholder="optional"></label>
<label><span>MakerWorld user name</span><input type="text" id="makerworld_user_name" placeholder="optional"></label>
<label><span>Bambu Studio version</span><input type="text" id="bambu_studio_version" placeholder="__VERSION__"></label>
</section>
__LOG__<script>
const $=id=>document.getElementById(id),defaults=__DEFAULTS__,fields=Object.keys(defaults);
// shown filled in when nothing is saved, and saved as nothing when left that way, so it follows the presets
const fill={bambu_studio_version:'__VERSION__'};
const read=el=>el.type==='checkbox'?el.checked:el.value.trim()===fill[el.id]?'':el.value.trim();
const show=cfg=>{cfg=Object.assign({},defaults,cfg);for(const k of fields){const el=$(k);if(document.activeElement===el)continue;if(el.type==='checkbox')el.checked=!!cfg[k];else el.value=cfg[k]||fill[k]||'';}};
__SCRIPT__
</script></body></html>"""

# the tab talks to the plugin; the page in the Plugins dialog's Config tab only reads and saves the config
TAB_PARTS = ('''<section><div id="project" class="muted"></div>
<label><span>This project exports as</span><select id="project_printer" disabled><option value="">The printer chosen below</option>__PRINTERS__</select></label>
<button id="go" disabled>Convert now</button><span id="status" role="status"></span></section>
''', '''<section><pre id="log"></pre></section>
''', r"""const send=m=>orca.postMessage(m);
for(const k of fields)$(k).onchange=e=>send({type:'set',key:k,value:read(e.target)});
$('project_printer').onchange=e=>send({type:'project_printer',value:e.target.value});
$('go').onclick=()=>send({type:'convert'});
orca.onMessage(m=>{
  if(typeof m==='string')m=JSON.parse(m);
  if(m.type!=='state')return;
  show(m.cfg);
  $('project').textContent=m.project?m.project+(m.dirty?'  (unsaved changes: the last saved version is what gets converted)':''):'Save the project as a .3mf file to convert it.';
  $('go').disabled=$('project_printer').disabled=!m.project;
  if(document.activeElement!==$('project_printer'))$('project_printer').value=m.override||'';
  $('status').textContent=m.status?m.time+'  '+m.status:'';
  $('status').className=m.ok?'':'bad';
  $('log').textContent=m.log||'';
});
send({type:'hello'});""")
CONFIG_PARTS = ("", "", r"""for(const k of fields){$(k).disabled=!!orca.getContext().readOnly;
  $(k).onchange=()=>orca.saveConfig(Object.assign({},saved,Object.fromEntries(fields.map(f=>[f,read($(f))]))));}
let saved={};  // what the page does not show (each project's own printer) is saved back as it came
orca.onConfig(cfg=>{saved=cfg||{};show(cfg);});""")
DEFAULTS = {"convert_on_save": True, "target_printer": "auto", "makerworld_user_id": "", "makerworld_user_name": "",
            "bambu_studio_version": ""}


def page_html(parts=TAB_PARTS):
    choices = [("auto", "Smallest Bambu printer that fits (keeps a Bambu printer as is)")]
    choices += [(model, model) for model in sorted(printers())]
    page = PAGE_HTML
    for mark, part in zip(("__TAB__", "__LOG__", "__SCRIPT__"), parts):
        page = page.replace(mark, part)
    page = page.replace("__LOGO__", LOGO_SVG).replace("__PRINTERS__", "".join(
        '<option value="%s">%s</option>' % (html.escape(value), html.escape(text)) for value, text in choices))
    return page.replace("__DEFAULTS__", json.dumps(DEFAULTS)).replace("__VERSION__", tables()["version"])


def is_users_project(path):
    """A saved project worth converting: a .3mf that is not our own output and not one of Orca's own files."""
    full = os.path.abspath(path)
    if not full.lower().endswith(".3mf") or full.lower().endswith(SUFFIX + ".3mf") or not os.path.isfile(full):
        return False
    homes = [os.path.join(os.environ.get("APPDATA") or "~", "OrcaSlicer"),
             "~/Library/Application Support/OrcaSlicer", "~/.config/OrcaSlicer"]  # plugins live in there too
    return not any(full.startswith(os.path.abspath(os.path.expanduser(h)) + os.sep) for h in homes)


if orca is not None:
    if hasattr(getattr(orca, "pages", None), "PagesPluginCapabilityBase"):
        class ExportToBambu(orca.pages.PagesPluginCapabilityBase):
            project = ""        # the saved project the tab is about
            status = ""         # one line on the last conversion
            status_ok = True
            status_time = ""
            report = ""         # the last conversion's log
            _job = None         # (project, notify) waiting for the worker
            _working = False
            _lock = threading.Lock()
            _seen = ({}, False)  # settings and unsaved-changes flag as last read on the UI thread

            def get_name(self):
                return "Export to Bambu"

            def get_ui(self):
                return page_html()

            def has_config_ui(self):
                return True

            def get_config_ui(self):
                return page_html(CONFIG_PARTS)

            def get_default_config(self):
                return dict(DEFAULTS)

            def _settings(self):
                cfg = self.get_default_config()
                # ponytail: one entry per project path, never pruned, and lost when the project is moved or
                # renamed. Keep it in the project file if Orca ever lets a plugin store something there.
                cfg["project_printers"] = {}
                try:
                    saved = json.loads(self.get_config() or "{}")
                    cfg.update({k: v for k, v in saved.items() if k in cfg and k != "project_printers"})
                    cfg["project_printers"] = {k: v for k, v in saved.get("project_printers", {}).items()
                                               if v == "auto" or v in printers()}
                except Exception:
                    pass  # nothing saved yet, or not ours: the defaults do
                if cfg["target_printer"] not in printers():
                    cfg["target_printer"] = "auto"
                return cfg

            def on_lifecycle_event(self, event, ctx):
                events = orca.LifecycleEvent
                if event in (events.ProjectOpened, events.ProjectAfterSave):
                    path = getattr(ctx, "name", "") or ""
                    if not is_users_project(path):
                        return
                    self.project = path
                    failed = getattr(ctx, "code", None) == orca.LifecycleEvtCode.Error
                    # Orca does not save a project that has no changes, so an opened project is brought up to
                    # date too when its copy is missing or older than it
                    if self._settings()["convert_on_save"] and not failed and (
                            event == events.ProjectAfterSave or copy_is_stale(path, output_path_for(path))):
                        self._convert(notify=True)
                elif event in (events.ProjectClosed, events.NewProject):
                    self.project = ""
                elif event != events.ProjectDirtyChanged:
                    return
                self._show()

            def on_message(self, msg):
                if isinstance(msg, str):
                    msg = json.loads(msg)
                msg = msg or {}
                if msg.get("type") == "convert":
                    self._convert(notify=False)
                elif msg.get("type") == "set" and msg.get("key") in self.get_default_config():
                    cfg = self._settings()
                    cfg[msg["key"]] = msg.get("value")
                    self.save_config(json.dumps(cfg))
                elif msg.get("type") == "project_printer" and self.project:
                    cfg = self._settings()
                    cfg["project_printers"].pop(self.project, None)
                    if msg.get("value"):
                        cfg["project_printers"][self.project] = msg["value"]
                    self.save_config(json.dumps(cfg))
                self._show()

            def _show(self, ui_thread=True):
                """Send the tab what to display. The tab may not be open, and then there is nobody to tell."""
                if ui_thread:  # Orca answers these on its UI thread only
                    try:
                        dirty = bool(orca.host.plater().is_project_dirty())
                    except Exception:
                        dirty = False
                    self._seen = (self._settings(), dirty)
                try:
                    self.post_message({"type": "state", "project": self.project, "cfg": self._seen[0],
                                       "override": self._seen[0]["project_printers"].get(self.project, ""),
                                       "dirty": self._seen[1], "status": self.status, "ok": self.status_ok,
                                       "time": self.status_time, "log": self.report})
                except Exception:
                    pass

            def _convert(self, notify):
                """Convert the project on a worker thread. A request made meanwhile runs after, once."""
                if not self.project:
                    return
                cfg = self._settings()
                cfg["target_printer"] = cfg["project_printers"].get(self.project) or cfg["target_printer"]
                with self._lock:
                    self._job = (self.project, cfg, notify)
                    if self._working:
                        return
                    self._working = True
                self._say("Converting...", True)
                threading.Thread(target=self._work, daemon=True).start()

            def _say(self, status, ok):
                self.status, self.status_ok, self.status_time = status, ok, time.strftime("%H:%M:%S")

            def _work(self):
                while True:
                    with self._lock:
                        job, self._job = self._job, None
                        if job is None:
                            self._working = False
                            return
                    path, cfg, notify = job
                    level = orca.host.ui.NotificationLevel.RegularNotificationLevel
                    try:
                        out, lines, info = convert_file(path, None, {
                            "target_printer": cfg["target_printer"],
                            "designer": str(cfg["makerworld_user_name"] or "").strip().lstrip("@"),
                            "designer_user_id": str(cfg["makerworld_user_id"] or "").strip(),
                            "bambu_studio_version": cfg["bambu_studio_version"]})
                        self._say("Saved %s for %s" % (os.path.basename(out), info["printer"]), True)
                        self.report = "\n".join({"warn": "! ", "detail": "    "}.get(lv, "") + text for lv, text in lines)
                        note = "Bambu Studio file saved: " + os.path.basename(out)
                    except PermissionError:
                        self._say("OrcaSlicer blocked access to the file. Allow it when OrcaSlicer asks, then press "
                                  "Convert now. Files with 'conf', 'cert' or 'secret' in their name are always "
                                  "blocked.", False)
                    except Exception as error:
                        self._say("Conversion failed: %s" % error, False)
                    if not self.status_ok:
                        level = orca.host.ui.NotificationLevel.WarningNotificationLevel
                        note, notify, self.report = "Export to Bambu: " + self.status, True, ""
                    self._show(ui_thread=False)
                    if notify:
                        try:
                            orca.host.ui.push_notification(level, note)
                        except Exception:
                            pass  # Orca is closing, or this build takes no notifications from here

        _capability = ExportToBambu
    else:
        class ExportToBambuNeedsPages(orca.script.ScriptPluginCapabilityBase):
            def get_name(self):
                return "Export to Bambu (needs OrcaSlicer 2.5+)"

            def execute(self):
                return orca.ExecutionResult.failure(
                    orca.PluginResult.RecoverableError,
                    "Export to Bambu shows as a tab, and this OrcaSlicer has no plugin tabs (orca.pages).")

        _capability = ExportToBambuNeedsPages

    @orca.plugin
    class ExportToBambuPlugin(orca.base):
        def register_capabilities(self):
            orca.register_capability(_capability)


# --- tables: written by tools/update_tables.py ---
_TABLES = """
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
HE2gexw+oBAAAA3+VFixQXOzADAAAAAARZWg==
"""
# --- end of tables ---

if __name__ == "__main__" and orca is None:
    import argparse
    cli = argparse.ArgumentParser(description="Save a Bambu Studio copy (<name>-bambu.3mf) of OrcaSlicer projects.")
    cli.add_argument("--printer", default="auto", choices=["auto", *sorted(printers())], metavar="PRINTER",
                     help='a printer model such as "Bambu Lab A1"; default: auto')
    cli.add_argument("files", nargs="+")
    args = cli.parse_args()
    failed = False
    for path in args.files:
        if path.lower().endswith(SUFFIX + ".3mf"):
            print("%s: skipped, already a Bambu copy" % path)
            continue
        try:
            written, messages, _ = convert_file(path, None, {"target_printer": args.printer})
        except Exception as error:
            print("%s: %s" % (path, error), file=sys.stderr)
            failed = True
            continue
        print(written)
        for level, text in messages:
            if level != "detail":
                print("  %s%s" % ("! " if level == "warn" else "", text))
    sys.exit(1 if failed else 0)
