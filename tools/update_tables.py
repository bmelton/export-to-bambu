#!/usr/bin/env python3
"""Rebuild the tables near the end of src/export_to_bambu.py from the slicers themselves.

    python3 tools/update_tables.py [--presets DIR] [--bs-ref TAG] [--orca-ref REF]

What goes in, and where it comes from:
- presets: an installed Bambu Studio's system presets (machine, process, filament), whole.
- types, enums, defaults, print, filament, machine, variant: Bambu Studio's setting definitions (PrintConfig.cpp, Preset.cpp).
- renames, enum_map: settings and values that Orca names differently, found by comparing Orca's
  PrintConfig.cpp with Bambu Studio's, plus the hand-checked RENAMED and VALUES below.

The two sources are AGPL-3.0, like this project. A release tag is downloaded once into tools/.cache; a branch
is downloaded again every run, since it moves.
"""
import argparse
import base64
import collections
import json
import lzma
import re
import textwrap
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src" / "export_to_bambu.py"
RAW = "https://raw.githubusercontent.com/%s/%s/src/libslic3r/%s"
MARK = "# --- tables: written by tools/update_tables.py ---\n"
END = "# --- end of tables ---\n"
# Orca settings that Bambu Studio has under another name and another label, so the label match in build() cannot
# pair them. Each was read in both PrintConfig.cpp files; build() stops when one no longer holds.
RENAMED = {
    "first_layer_flow_ratio": "initial_layer_flow_ratio",
    "infill_anchor": "sparse_infill_anchor",
    "infill_anchor_max": "sparse_infill_anchor_max",
    "lateral_lattice_angle_1": "sparse_infill_lattice_angle_1",
    "lateral_lattice_angle_2": "sparse_infill_lattice_angle_2",
    # Orca's own handle_legacy() reads Bambu Studio's three names as these
    "sparse_infill_filament_id": "sparse_infill_filament",
    "internal_solid_filament_id": "solid_infill_filament",
    "outer_wall_filament_id": "wall_filament",
    "role_based_wipe_speed": "role_base_wipe_speed",
    "support_ironing": "enable_support_ironing",
    "wipe_tower_max_purge_speed": "prime_tower_max_speed",
    "notes": "process_notes",
    "only_one_wall_top": "top_one_wall_type",
    "wipe_tower_wall_type": "prime_tower_rib_wall",
}
# The two of those whose values differ as well: {Bambu Studio's setting: {Orca's value: Bambu Studio's}}
VALUES = {
    "top_one_wall_type": {"0": "not apply", "1": "all top"},  # a switch in Orca
    "prime_tower_rib_wall": {"rectangle": "0", "cone": "0", "rib": "1"},  # a switch in Bambu Studio
    # both slicers turned the old switch's "off" into the middle level: moderate in Orca, partial in Bambu Studio.
    # Orca's "critical only" has no twin; partial is the nearest that still adds some.
    "ensure_vertical_shell_thickness": {"none": "disabled", "ensure_critical_only": "partial",
                                        "ensure_moderate": "partial", "ensure_all": "enabled"},
}
ADD = re.compile(r'\bdef\s*=\s*this->add(?:_nullable)?\(\s*"([^"]+)"\s*,\s*co(\w+)\s*\)\s*;')


def source(repo, ref, name):
    f = ROOT / "tools" / ".cache" / repo.split("/")[1] / ref / name
    if not f.exists() or not re.fullmatch(r"v\d[\w.-]*", ref):  # a branch moves: fetch it again
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(urllib.request.urlopen(RAW % (repo, ref, name)).read())
    return f.read_text(encoding="utf-8", errors="replace")


def definitions(src):
    """{setting: {type, default, label, values: enum names it lists, enum: its C++ enum type}} from a PrintConfig.cpp."""
    parts = ADD.split(src)
    out = {}
    for key, typ, body in zip(parts[1::3], parts[2::3], parts[3::3]):
        label = re.search(r'def->label\s*=\s*L?\(?"([^"]*)"', body)
        enum = re.search(r"enum_keys_map\s*=\s*&ConfigOptionEnum<(\w+)>", body)
        default = re.search(r"set_default_value\(\s*new ConfigOption\w+\s*[({]\s*(-?[\d.]+|true|false)\s*[)}]\s*\)", body)
        default = default and {"true": "1", "false": "0"}.get(default.group(1)) or default and "%g" % float(default.group(1))
        out[key] = {"type": typ, "default": default, "label": label.group(1) if label else "", "enum": enum.group(1) if enum else None,
                    "values": re.findall(r'def->enum_values\.(?:push_back|emplace_back)\("([^"]*)"\)', body)}
    return out


def enum_names(src):
    """{C++ enum type: {value name: enum constant}}, from the s_keys_map_* tables."""
    return {m.group(1): dict(re.findall(r'\{\s*"([^"]*)"\s*,[^{}]*?(\w+)\s*\)?\s*\}', m.group(2)))
            for m in re.finditer(r"\bs_keys_map_(\w+)\s*=?\s*\{(.*?)\};", src, re.S)}


def string_list(src, name):
    body = re.search(r"\b%s\s*=?\s*\{(.*?)\};" % name, src, re.S).group(1)
    return re.findall(r'"([^"]+)"', re.sub(r"/\*.*?\*/|//[^\n]*", "", body, flags=re.S))


def build(presets_dir, bs_ref, orca_ref):
    bs = source("bambulab/BambuStudio", bs_ref, "PrintConfig.cpp")
    bs_preset = source("bambulab/BambuStudio", bs_ref, "Preset.cpp")
    orca = source("OrcaSlicer/OrcaSlicer", orca_ref, "PrintConfig.cpp")
    b, o = definitions(bs), definitions(orca)
    bn, on = enum_names(bs), enum_names(orca)

    # a setting only one slicer has, whose label and type exactly one setting in the other has
    ident = lambda d: (d["label"], d["type"])
    cb, co = (collections.Counter(ident(d) for d in defs.values()) for defs in (b, o))
    by_ident = {ident(d): k for k, d in b.items()}
    renames = {k: by_ident[ident(d)] for k, d in o.items()
               if k not in b and d["label"] and co[ident(d)] == 1 and cb[ident(d)] == 1 and by_ident[ident(d)] not in o}
    for old, new in RENAMED.items():
        assert old in o and old not in b and new in b and new not in o, "no longer a rename: %s -> %s" % (old, new)
    renames.update(RENAMED)
    theirs = {v: k for k, v in renames.items()}

    enums, enum_map = {}, dict(VALUES)
    for k, d in b.items():
        if not d["type"].startswith("Enum"):
            continue
        names = bn.get(d["enum"], {})
        enums[k] = d["values"] or list(names)
        od = o.get(theirs.get(k, k)) or {}
        mine = {c: n for n, c in names.items() if n in enums[k]}
        diff = {n: mine[c] for n, c in on.get(od.get("enum"), {}).items() if c in mine and n not in enums[k]}
        if diff:
            enum_map[k] = diff

    presets = {}
    for kind in ("machine", "process", "filament"):
        for f in sorted((presets_dir / kind).rglob("*.json")):
            p = json.loads(f.read_text(encoding="utf-8"))
            if "name" in p:
                presets.setdefault(kind, {})[p["name"]] = p
    return {
        "version": json.loads((presets_dir.parent / "BBL.json").read_text(encoding="utf-8"))["version"],
        "sources": {"bambu_studio": bs_ref, "orcaslicer": orca_ref},  # the PrintConfig.cpp files read
        "presets": presets,
        "types": {k: d["type"] for k, d in b.items()},
        "enums": enums, "enum_map": enum_map, "renames": renames,
        "print": string_list(bs_preset, "s_Preset_print_options"),
        "filament": string_list(bs_preset, "s_Preset_filament_options"),
        "machine": string_list(bs_preset, "s_Preset_printer_options")
                   + string_list(bs_preset, "s_Preset_machine_limits_options")
                   + string_list(bs, "m_extruder_option_keys"),
        # settings with one value per extruder variant, and whose variants they follow
        "variant": {k: kind for kind in ("print", "filament") for k in string_list(bs, kind + "_options_with_variant")},
        # what a filament preset that leaves a setting out gets (only the plain numbers and switches)
        "defaults": {k: b[k]["default"] for k in string_list(bs_preset, "s_Preset_filament_options")
                     if k in b and b[k]["default"] is not None},
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--presets", type=Path,
                    default=Path.home() / "Library/Application Support/BambuStudio/system/BBL")
    ap.add_argument("--bs-ref", default="v02.09.02.65", help="Bambu Studio tag or branch")
    ap.add_argument("--orca-ref", default="v2.5.4", help="OrcaSlicer tag or branch")
    a = ap.parse_args()
    t = build(a.presets, a.bs_ref, a.orca_ref)
    blob = base64.b64encode(lzma.compress(json.dumps(t, separators=(",", ":")).encode(), preset=9)).decode()
    text = SRC.read_text(encoding="utf-8")
    SRC.write_text(text[:text.index(MARK)] + MARK + '_TABLES = """\n%s\n"""\n' % "\n".join(textwrap.wrap(blob, 118))
                   + text[text.index(END):], encoding="utf-8")
    print("presets %s, sources %s: %s; %d renames, %d enums; %d KB embedded" % (
        t["version"], " + ".join(t["sources"].values()), ", ".join("%d %s" % (len(v), k) for k, v in t["presets"].items()),
        len(t["renames"]), len(t["enums"]), len(blob) // 1024))


if __name__ == "__main__":
    main()
