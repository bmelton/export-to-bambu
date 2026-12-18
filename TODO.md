# To do

- **Branded Bambu filaments.** Turn another maker's filament into the nearest Bambu one with the nearest
  colour (eSun matte PLA becomes Bambu PLA Matte) instead of the Generic preset for its type. MakerWorld
  rejects filaments that are not Bambu's.
- **Reconvert when a setting changes (maybe).** Today the copy is rewritten on save, or on open when it is
  missing or older. Against it: a published, tuned Bambu profile should not change just because the project
  was adjusted to print locally on another printer. If built, make it an option that is off by default.
- **Fit check.** Respect the printer's exclusion zones and the smaller area each nozzle of a two-nozzle
  printer can reach. Today the plate's bounding box is compared with the bed.
- **"Auto" ignores materials.** A small ABS part goes to the A1 mini, which has no ABS preset, and falls back
  to another material. Auto should pass over printers that have no preset for one of the project's materials.
- **Filament roles.** Orca's inner wall, top surface, bottom surface and brim filament settings have no
  Bambu Studio setting and are dropped (the outer wall's becomes Bambu Studio's one wall filament). Warn in
  the log when a project uses one, and list it under Limits in the README; consider writing colour painting
  for top and bottom surfaces.
- **OpenPrint3D.** Export the machine and filament profiles in OpenPrint3D's format
  (https://github.com/OpenPrint3D/OpenPrint3D).
- **Mixed filaments, the rest.** Mixed filaments are carried and slice mixed in Bambu Studio 2.9. Untested:
  gradients, a project whose `enable_mixed_color_sublayer` is on, and objects painted in a mixed filament.
- **Designer name and profile IDs in the header.** Look into writing them properly: `Designer`,
  `DesignerUserId`, `ProfileUserId`, `ProfileUserName`, `DesignProfileId`, `DesignModelId`. Today only the
  first two are set, and only when the options are filled in; a project downloaded from MakerWorld keeps its
  original author's values in the rest.
- **Prime tower room, per plate.** Auto keeps room for a tower when the project uses more than one filament,
  so a one-colour plate in a two-colour project gets room it does not need. Count each plate's filaments.
- **Prime tower size.** The room kept is a fixed 60 mm square (`TOWER`); the real tower's depth is known only
  after slicing. Raise it, or estimate it from the purge volumes, if a large tower runs into the objects.
