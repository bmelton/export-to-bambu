# Export to Bambu

An OrcaSlicer plugin that saves a Bambu Studio copy of your project, already set to the Bambu Lab
printer you choose. Save `goose.3mf` in Orca and `goose-bambu.3mf` appears beside it; open that in
Bambu Studio, or upload it to MakerWorld, without first changing it from "Snapmaker U1" or whatever
you actually print on.

Not affiliated with or endorsed by Bambu Lab. "Bambu Lab", "Bambu Studio" and "MakerWorld" are
trademarks of their owner, used here only to say what the files are for.

It runs anywhere Orca's Python plugins run (macOS, Windows, Linux) and needs nothing but the
standard library.

## Features

- **Mixed filaments stay mixed.** A colour you blended from two filaments in Orca arrives in Bambu Studio
  (2.9 or newer) as the same blend of the same two filaments, not as one flat colour.
- **Any printer to any Bambu Lab printer**: pick one of the 16, or let it take the smallest that fits.
  A project can have its own choice, say the H2D for the one that needs two nozzles.
- **Bambu Studio's own presets** for printer, process and filaments, with the settings you changed put back on top.
- **Branded Bambu filaments are recognised**; others become the Generic preset for their type. Colours are kept.
- **Multi-plate projects** keep every object on its own plate, in the same spot.
- **Settings the two slicers name differently** are translated.
- **Automatic**: the copy is written on every save, or on demand, and from the command line.
- **MakerWorld-ready header**, with your designer name and user ID if you fill them in.

## What the copy contains

- **Printer**: the Bambu Lab printer you picked, with Bambu Studio's own preset for it. Machine
  G-code, limits and bed size from the old printer are gone.
- **Process**: the printer's Bambu preset nearest in layer height, plus the settings your project
  marks as changed from its own preset.
- **Filaments**: the Bambu preset of the same name when the printer has one (a "Bambu PLA Metal" stays
  one), otherwise "Generic PLA", "Generic PETG" and so on by filament type, again with your changed
  settings. A type the printer has no preset for (ABS on an A1 mini) gets the nearest one by nozzle
  temperature, with a warning. Colours are kept, and a filament mixed from two others stays mixed
  (Bambu Studio 2.9 or newer).
- **Objects**: moved so each stays on its own plate, in the same spot relative to the bed centre.
  A plate that would hang off a smaller bed is centred instead. The prime tower goes to a free spot beside
  the objects, which move over just enough when the bed has room only that way.
- **Settings Bambu Studio names or writes differently** are translated. The ones it has no equivalent
  for are left out and listed in the log.

## Install

Copy `dist/export_to_bambu.py` to

    ~/Library/Application Support/OrcaSlicer/orca_plugins/export_to_bambu.py/export_to_bambu.py

(the folder is named like the file) and restart Orca. It needs OrcaSlicer 2.5 or newer, which adds
plugin tabs. The plugin shows up as an **Export to Bambu** tab.

## Options

| Option | Default | What it does |
| --- | --- | --- |
| Convert on save (`convert_on_save`) | on | Write the `-bambu.3mf` copy every time the project is saved, and when a project is opened whose copy is missing or older than it (Orca skips Save when nothing has changed). **Convert now** does it on demand. |
| Target printer (`target_printer`) | Smallest that fits | See below. |
| This project exports as | The printer chosen below | In the tab, above **Convert now**: a printer for the open project only, used every time it is converted. Remembered by the project's path, so it is forgotten when the file is moved or renamed. |
| MakerWorld user ID | empty | Your numeric MakerWorld ID. Written as `DesignerUserId`. MakerWorld does not show it on your profile; it is the `uid` in the site's own requests (browser developer tools, Network tab). |
| Bambu Studio version (`bambu_studio_version`) | the presets' | The release the copy says it was saved by, like `02.09.02.65`. Empty uses the version of the embedded presets. |
| MakerWorld user name | empty | Written as `Designer`. Shown as the author when the file is opened; MakerWorld does not check it. |

Target printer:

- **Smallest Bambu printer that fits** tries A1 mini, A1, A2L, H2S, H2D in that order and takes the
  first whose bed and height hold every plate, with room beside it for the prime tower when the project uses more
  than one filament. A project that is already on a Bambu printer is left on it.
- Or name any of the 16 Bambu Lab printers. The project's nozzle size is used when that printer has it,
  otherwise 0.4.

## Command line

    python3 src/export_to_bambu.py --printer="Bambu Lab H2D" project.3mf

`--printer` takes the same values as the option (`auto` when left out).

## Limits

- Only the process and filament settings the project marks as changed from its own presets are
  carried. Everything else takes the Bambu preset's value, so check speeds and supports after opening.
- The printer is always Bambu's preset as it is: printer settings you changed are not carried, also
  when the project was on a Bambu printer already. Custom G-code is never carried.
- "Fits" compares the plate's bounding box with the bed. It ignores exclusion zones and the smaller
  area each nozzle of a two-nozzle printer can reach.
- Another maker's filament becomes Bambu's *Generic* preset for its type, not the nearest branded
  Bambu filament and colour.
- Objects that sit beside the plates, on none of them, are not moved to the new bed.

## Development

    python3 -m unittest discover tests

`src/export_to_bambu.py` is the whole plugin; `dist/` holds the copy to install. The table at its end
(Bambu Studio's system presets and setting definitions, compressed) is written by

    python3 tools/update_tables.py

which reads the presets of an installed Bambu Studio (`~/Library/Application Support/BambuStudio/system/BBL`
by default) and downloads the setting definitions from the Bambu Studio and OrcaSlicer sources, at the release
tags given by `--bs-ref` and `--orca-ref`. Run
it after Bambu Studio adds a printer or a filament.

Converted files were checked by slicing them with Bambu Studio 2.9's command line
(`BambuStudio --slice 0 --outputdir out file-bambu.3mf`), which is a good way to test changes. The tests do it
too when Bambu Studio is installed (in /Applications, on the PATH, or named by `BAMBU_STUDIO`), and skip it
otherwise.

## Licence

Copyright (C) 2026 Barry Melton. Licensed under the GNU Affero General Public License, version 3: see
[LICENSE](LICENSE). The embedded presets and setting definitions come from Bambu Studio and
OrcaSlicer, which are both AGPL-3.0.
