import io
import json
import re
import sys
import unittest
import zipfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

import export_to_bambu as e  # noqa: E402

BED = 270  # a made-up 270 mm printer that is not a Bambu one
CUBE = "".join('<triangle v1="%d" v2="%d" v3="%d"/>' % t for t in (  # vertex 4x + 2y + z, as project() lists them
    (0, 2, 6), (0, 6, 4), (1, 5, 7), (1, 7, 3), (0, 4, 5), (0, 5, 1),
    (2, 3, 7), (2, 7, 6), (0, 1, 3), (0, 3, 2), (4, 6, 7), (4, 7, 5)))
RELS = ('<?xml version="1.0" encoding="UTF-8"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/'
        'relationships">%s</Relationships>')
REL = '<Relationship Target="/%s" Id="rel-%d" Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"/>'


def project(sizes, **settings):
    """An Orca-style 3MF with one box of each (x, y, z) size, each centred on its own plate. Bambu Studio can slice it."""
    cols = next(c for c in range(1, 99) if c * c >= len(sizes))
    items, objects, files, plates = [], [], {}, []
    for n, (sx, sy, sz) in enumerate(sizes):
        oid = n + 1
        verts = "".join('<vertex x="%g" y="%g" z="%g"/>' % (x, y, z)
                        for x in (-sx / 2, sx / 2) for y in (-sy / 2, sy / 2) for z in (0, sz))
        files["3D/Objects/object_%d.model" % oid] = (
            '<model><resources><object id="1" type="model"><mesh><vertices>%s</vertices><triangles>%s</triangles>'
            '</mesh></object></resources></model>' % (verts, CUBE))
        objects.append('<object id="%d" type="model"><components><component p:path="/3D/Objects/object_%d.model"'
                       ' objectid="1" transform="1 0 0 0 1 0 0 0 1 0 0 0"/></components></object>' % (oid, oid))
        x = BED / 2 + (n % cols) * BED * 1.2
        y = BED / 2 - (n // cols) * BED * 1.2
        items.append('<item objectid="%d" transform="1 0 0 0 1 0 0 0 1 %g %g 0" printable="1"/>' % (oid, x, y))
        plates.append('<plate><metadata key="plater_id" value="%d"/><metadata key="plater_name" value="lid"/><model_instance><metadata key="object_id"'
                      ' value="%d"/><metadata key="instance_id" value="0"/></model_instance></plate>' % (oid, oid))
        box = [BED / 2 - sx / 2, BED / 2 - sy / 2, BED / 2 + sx / 2, BED / 2 + sy / 2]  # where it is on its own plate
        files["Metadata/plate_%d.json" % oid] = json.dumps({"bbox_all": box, "bbox_objects": [{"bbox": box}]})
    files["3D/3dmodel.model"] = (
        '<?xml version="1.0" encoding="UTF-8"?><model unit="millimeter" xmlns="http://schemas.microsoft.com/'
        '3dmanufacturing/core/2015/02" xmlns:p="http://schemas.microsoft.com/3dmanufacturing/production/2015/06" '
        'requiredextensions="p"><metadata name="Application">'
        'OrcaSlicer-2.3.0</metadata><resources>%s</resources><build>%s</build></model>'
        % ("".join(objects), "".join(items)))
    files["_rels/.rels"] = RELS % (REL % ("3D/3dmodel.model", 1))
    files["3D/_rels/3dmodel.model.rels"] = RELS % "".join(
        REL % ("3D/Objects/object_%d.model" % (n + 1), n + 2) for n in range(len(sizes)))
    files["Metadata/model_settings.config"] = "<config>%s%s</config>" % (
        "".join('<object id="%d"><metadata key="name" value="box"/><part id="1" subtype="normal_part"></part>'
                '</object>' % (n + 1) for n in range(len(sizes))), "".join(plates))
    files["Metadata/project_settings.config"] = json.dumps({
        "printer_model": "Test Printer", "printer_settings_id": "Test Printer 0.4", "nozzle_diameter": ["0.4"],
        "printable_area": ["0x0", "%dx0" % BED, "%dx%d" % (BED, BED), "0x%d" % BED], "printable_height": "400",
        "print_settings_id": "0.20mm Test", "layer_height": "0.2", "line_width": "110%",
        "filament_settings_id": ["Some PLA"], "filament_type": ["PLA"], "filament_colour": ["#FF0000"], "flush_volumes_matrix": ["0"],
        "before_layer_change_gcode": "NOT_FOR_BAMBU", "different_settings_to_system": ["line_width", "", ""],
        "print_compatible_printers": ["Test Printer 0.4"], "inherits_group": ["", "", ""], **settings})
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as z:
        for k, v in files.items():
            z.writestr(k, v)
    return buf.getvalue()


def convert(sizes, printer, options=None, **settings):
    out, _, _ = e.convert_bytes(project(sizes, **settings), {"target_printer": printer, **(options or {})})
    z = zipfile.ZipFile(io.BytesIO(out))
    cfg = json.loads(z.read("Metadata/project_settings.config"))
    items = [[float(v) for v in t.split()[9:11]]
             for t in re.findall(r'<item\b[^>]*transform="([^"]*)"', z.read("3D/3dmodel.model").decode())]
    plates = [json.loads(z.read(n)) for n in sorted(z.namelist()) if re.search(r"plate_\d+\.json$", n)]
    cfg["parts"] = z.read("Metadata/model_settings.config").decode()
    cfg["3dmodel"] = z.read("3D/3dmodel.model").decode()  # the main model file, for its header
    return cfg, items, plates


class Retarget(unittest.TestCase):
    def test_auto_picks_smallest_printer_that_fits(self):
        self.assertEqual(convert([(50, 50, 20)], "auto")[0]["printer_model"], "Bambu Lab A1 mini")
        self.assertEqual(convert([(50, 50, 20), (200, 200, 20)], "auto")[0]["printer_model"], "Bambu Lab A1")
        self.assertEqual(convert([(300, 50, 20)], "auto")[0]["printer_model"], "Bambu Lab A2L")
        self.assertEqual(convert([(50, 50, 330)], "auto")[0]["printer_model"], "Bambu Lab H2S")

    def test_unknown_printer_warns_and_falls_back_to_auto(self):
        _, lines, info = e.convert_bytes(project([(50, 50, 20)]), {"target_printer": "A1"})
        self.assertEqual(info["printer"], "Bambu Lab A1 mini 0.4 nozzle")
        self.assertIn(("warn", "A1 is not a Bambu Lab printer: choosing one instead."), lines)

    def test_file_names_bambu_presets_and_nothing_of_the_old_printer(self):
        cfg, _, _ = convert([(50, 50, 20)], "Bambu Lab A1")
        self.assertEqual(cfg["printer_settings_id"], "Bambu Lab A1 0.4 nozzle")
        self.assertIn("Bambu Lab A1 0.4 nozzle", cfg["print_compatible_printers"])
        self.assertEqual(cfg["print_settings_id"], "0.20mm Standard @BBL A1")
        self.assertEqual(cfg["filament_settings_id"], ["Generic PLA @BBL A1"])
        self.assertEqual(cfg["different_settings_to_system"][-1], "")  # no printer overrides
        self.assertNotIn("NOT_FOR_BAMBU", json.dumps(cfg))
        self.assertNotIn("Test Printer", json.dumps(cfg))
        self.assertEqual(cfg["line_width"], "0.44")  # 110% of a 0.4 nozzle; Bambu Studio rejects percentages
        self.assertEqual(cfg["different_settings_to_system"][0], "line_width")  # or Bambu Studio's window drops it

    def test_settings_orca_names_differently_are_carried(self):
        cfg, _, _ = convert([(50, 50, 20)], "Bambu Lab A1", first_layer_flow_ratio="0.9", only_one_wall_top="1",
                            wipe_tower_wall_type="cone", ensure_vertical_shell_thickness="ensure_moderate",
                            different_settings_to_system=["first_layer_flow_ratio;only_one_wall_top;wipe_tower_wall_type;"
                                                          "ensure_vertical_shell_thickness", "", ""])
        self.assertEqual(cfg["ensure_vertical_shell_thickness"], "partial")
        self.assertIn('key="plater_name" value="lid"', cfg["parts"])  # a plate keeps its name
        self.assertEqual(cfg["initial_layer_flow_ratio"], "0.9")
        self.assertEqual(cfg["top_one_wall_type"], "all top")
        self.assertEqual(cfg["prime_tower_rib_wall"], "0")
        self.assertNotIn("first_layer_flow_ratio", cfg)

    def test_material_the_printer_lacks_gets_the_nearest_preset(self):
        abs_ = dict(filament_type=["ABS"], nozzle_temperature=["270"])
        self.assertEqual(convert([(50, 50, 20)], "Bambu Lab A1", **abs_)[0]["filament_settings_id"], ["Generic ABS @BBL A1"])
        mini = convert([(50, 50, 20)], "Bambu Lab A1 mini", **abs_)[0]["filament_settings_id"][0]  # it has no ABS
        self.assertRegex(mini, "^Generic (?!PLA)")

    def test_mixed_filament_stays_mixed(self):
        cfg, _, _ = convert([(50, 50, 20)], "Bambu Lab A1", filament_settings_id=["Some PLA"] * 3,
                            filament_type=["PLA"] * 3, filament_colour=["#FF0000", "#000000", "#800000"],
                            filament_is_mixed=["0", "0", "1"], filament_mixed_components=["", "", "1,2"],
                            filament_mixed_sublayer_ratios=["", "", "0.5000,0.5000"], filament_mixed_not_bambus=["", "", "x"])
        self.assertEqual(cfg["filament_is_mixed"], ["0", "0", "1"])
        self.assertEqual(cfg["filament_mixed_components"], ["", "", "1,2"])
        self.assertEqual(cfg["filament_mixed_sublayer_ratios"], ["", "", "0.5000,0.5000"])
        self.assertNotIn("filament_mixed_not_bambus", cfg)

    def test_header_is_the_one_bambu_studio_writes(self):
        cfg, _, _ = convert([(50, 50, 20)], "Bambu Lab A1", {"designer": "me", "bambu_studio_version": "02.09.02.65"})
        head = cfg["3dmodel"]
        for line in ('<metadata name="Application">BambuStudio-02.09.02.65<', '<metadata name="BambuStudio:3mfVersion">1<',
                     '<metadata name="Designer">me<', '<metadata name="License"></metadata>', '<metadata name="CreationDate">20'):
            self.assertIn(line, head)
        self.assertEqual(head.count('name="Designer"'), 1)
        self.assertEqual(cfg["version"], "02.09.02.65")
        self.assertEqual(convert([(50, 50, 20)], "Bambu Lab A1", {"bambu_studio_version": "2.9"})[0]["version"], e.tables()["version"])

    def test_two_nozzle_printer_shapes(self):
        cfg, _, _ = convert([(50, 50, 20)], "Bambu Lab H2D")
        self.assertEqual(len(cfg["nozzle_diameter"]), 2)
        self.assertEqual(len(cfg["flush_volumes_matrix"]), 1 * 1 * 2)
        pairs = len(cfg["print_extruder_variant"])
        self.assertEqual(len(cfg["outer_wall_speed"]), pairs)

    def test_objects_move_to_the_same_plate_on_the_new_grid(self):
        cfg, items, plates = convert([(50, 50, 20)] * 3, "Bambu Lab A1")  # 256 mm bed, 2 columns
        self.assertEqual(items, [[128, 128], [128 + 256 * 1.2, 128], [128, 128 - 256 * 1.2]])
        self.assertEqual(len(plates), 3)
        for p in plates:  # plate files hold positions relative to their own plate
            self.assertEqual(p["bbox_all"], [103, 103, 153, 153])

    def test_auto_leaves_room_for_the_prime_tower(self):
        two = {"filament_settings_id": ["Some PLA", "Other PLA"], "filament_type": ["PLA", "PLA"]}
        self.assertEqual(convert([(130, 130, 20)], "auto")[0]["printer_model"], "Bambu Lab A1 mini")
        self.assertEqual(convert([(130, 130, 20)], "auto", **two)[0]["printer_model"], "Bambu Lab A1")
        self.assertEqual(convert([(130, 130, 20)], "auto", enable_prime_tower="0", **two)[0]["printer_model"],
                         "Bambu Lab A1 mini")

    def test_prime_tower_stays_off_the_objects(self):
        two = {"filament_settings_id": ["Some PLA", "Other PLA"], "filament_type": ["PLA", "PLA"]}
        for size in (50, 100):  # room beside it as it is; room only once the objects are pushed aside
            cfg, _, plates = convert([(size, size, 20)] * 2, "Bambu Lab A1 mini", **two)
            for p, x, y in zip(plates, cfg["wipe_tower_x"], cfg["wipe_tower_y"]):
                x0, y0, x1, y1 = p["bbox_all"]
                x, y = float(x) - e.INSET, float(y) - e.INSET
                self.assertTrue(0 <= x <= 180 - e.TOWER and 0 <= y <= 180 - e.TOWER)
                self.assertFalse(x < x1 and x + e.TOWER > x0 and y < y1 and y + e.TOWER > y0, (size, p, x, y))

    def test_copy_is_stale_when_missing_or_older_than_the_project(self):
        import os, tempfile
        with tempfile.TemporaryDirectory() as d:
            src, dst = os.path.join(d, "a.3mf"), os.path.join(d, "a-bambu.3mf")
            open(src, "w").close()
            self.assertTrue(e.copy_is_stale(src, dst))
            open(dst, "w").close()
            os.utime(src, (100, 100)), os.utime(dst, (200, 200))
            self.assertFalse(e.copy_is_stale(src, dst))
            os.utime(src, (300, 300))
            self.assertTrue(e.copy_is_stale(src, dst))

    def test_failed_write_leaves_the_last_good_copy(self):
        import os, tempfile
        from unittest import mock
        with tempfile.TemporaryDirectory() as d:
            src, dst = os.path.join(d, "a.3mf"), os.path.join(d, "a-bambu.3mf")
            with open(src, "wb") as f:
                f.write(project([(20, 20, 20)]))
            with open(dst, "wb") as f:
                f.write(b"last good copy")
            with mock.patch.object(e.os, "replace", side_effect=OSError("disk full")):
                self.assertRaises(OSError, e.convert_file, src)
            with open(dst, "rb") as f:
                self.assertEqual(f.read(), b"last good copy")
            self.assertEqual(sorted(os.listdir(d)), ["a-bambu.3mf", "a.3mf"])
            e.convert_file(src)
            self.assertTrue(zipfile.is_zipfile(dst))

    def test_cli_skips_bad_files_and_its_own_output(self):
        import os, subprocess, tempfile
        with tempfile.TemporaryDirectory() as d:
            names = ["bad.3mf", "good.3mf", "old-bambu.3mf"]
            for name, data in zip(names, [b"not a zip", project([(20, 20, 20)]), project([(20, 20, 20)])]):
                with open(os.path.join(d, name), "wb") as f:
                    f.write(data)
            run = subprocess.run([sys.executable, e.__file__, *names], cwd=d, capture_output=True, text=True)
            self.assertEqual(run.returncode, 1)
            self.assertIn("bad.3mf: ", run.stderr)
            self.assertIn("old-bambu.3mf: skipped", run.stdout)
            self.assertEqual(sorted(os.listdir(d)), ["bad.3mf", "good-bambu.3mf", "good.3mf", "old-bambu.3mf"])



def bambu_studio():
    """Bambu Studio's program: $BAMBU_STUDIO, else on the PATH, else the usual Mac app. None when there is none."""
    import os, shutil
    for found in (os.environ.get("BAMBU_STUDIO"), shutil.which("BambuStudio"),
                  "/Applications/BambuStudio.app/Contents/MacOS/BambuStudio"):
        if found and os.path.isfile(found):
            return found
    return None


@unittest.skipUnless(bambu_studio(), "Bambu Studio is not installed (set BAMBU_STUDIO to its program)")
class SlicesInBambuStudio(unittest.TestCase):
    def test_copy_slices_on_bambu_printers(self):
        import os, subprocess, tempfile
        for printer in ("auto", "Bambu Lab A1", "Bambu Lab X1 Carbon", "Bambu Lab H2D"):
            with self.subTest(printer=printer), tempfile.TemporaryDirectory() as d:
                src = os.path.join(d, "box.3mf")
                with open(src, "wb") as f:
                    f.write(project([(20, 20, 20)]))
                copy, _, _ = e.convert_file(src, None, {"target_printer": printer})
                run = subprocess.run([bambu_studio(), "--slice", "0", "--outputdir", os.path.join(d, "out"), copy],
                                     capture_output=True, text=True, timeout=300)
                self.assertEqual(run.returncode, 0, run.stdout[-2000:] + run.stderr[-2000:])
                with open(os.path.join(d, "out", "result.json")) as f:
                    self.assertEqual(json.load(f)["return_code"], 0)
                self.assertGreater(os.path.getsize(os.path.join(d, "out", "plate_1.gcode")), 0)


if __name__ == "__main__":
    unittest.main()
