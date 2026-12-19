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
HD2gfxw+oBAAAA34uSLRQXOzADAAAAAARZWg==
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
