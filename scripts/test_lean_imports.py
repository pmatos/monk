"""Tests for scripts/lean_imports.py. Run: python scripts/test_lean_imports.py"""

import io
import subprocess
import tempfile
import unittest
from pathlib import Path

from lean_imports import HEADER, TARGETS, Target, modules, render, run, tracked

KOAN = TARGETS[0]
TEST = TARGETS[1]
DOCS = TARGETS[2]


class Modules(unittest.TestCase):
    def test_takes_every_module_under_the_directory_sorted(self):
        files = [
            "lean/Koan/Sum/Lift.lean",
            "lean/Koan/Core/Types.lean",
            "lean/Koan/A.lean",
        ]
        self.assertEqual(
            modules(KOAN, files), ["Koan.A", "Koan.Core.Types", "Koan.Sum.Lift"]
        )

    def test_ignores_files_outside_the_directory_and_other_files(self):
        files = [
            "lean/Koan.lean",
            "lean/KoanRef/Machine.lean",
            "lean/Koan/README.md",
            "lean/KoanTests/X.lean",
            "lean/Koan/X.lean",
        ]
        self.assertEqual(modules(KOAN, files), ["Koan.X"])

    def test_skips_the_chapters_and_the_file_itself(self):
        files = [
            "docs/spec/KoanSpec/Chapters/Traces.lean",
            "docs/spec/KoanSpec/ReadableDocs.lean",
            "docs/spec/KoanSpec/Core/Trace.lean",
            "docs/spec/KoanSpec/Prelude.lean",
        ]
        self.assertEqual(
            modules(DOCS, files), ["KoanSpec.Core.Trace", "KoanSpec.Prelude"]
        )

    def test_a_file_listed_twice_is_imported_once(self):
        files = ["lean/Koan/X.lean", "lean/Koan/X.lean"]
        self.assertEqual(modules(KOAN, files), ["Koan.X"])

    def test_sorts_by_name_not_by_path(self):
        files = ["lean/Koan/Ab.lean", "lean/Koan/A/B.lean"]
        self.assertEqual(modules(KOAN, files), ["Koan.A.B", "Koan.Ab"])


class Render(unittest.TestCase):
    def test_fixed_imports_come_first_and_once(self):
        files = ["lean/KoanTest/B.lean", "lean/KoanTest/A.lean"]
        text = render(TEST, files)
        imports = [line for line in text.splitlines() if line.startswith("import ")]
        self.assertEqual(
            imports[: len(TEST.fixed)], [f"import {m}" for m in TEST.fixed]
        )
        self.assertEqual(
            imports[len(TEST.fixed) :], ["import KoanTest.A", "import KoanTest.B"]
        )

    def test_starts_with_the_header_and_ends_with_the_tail(self):
        text = render(TEST, ["lean/KoanTest/A.lean"])
        self.assertTrue(text.startswith(HEADER))
        self.assertTrue(text.endswith("\n\n" + TEST.tail))

    def test_header_is_a_comment_so_imports_stay_first(self):
        for line in HEADER.splitlines():
            self.assertTrue(line.startswith("-- "), line)

    def test_no_tail_ends_after_the_imports(self):
        self.assertEqual(render(KOAN, ["lean/Koan/A.lean"]), HEADER + "import Koan.A\n")


class Run(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.target = Target(
            path="lean/Koan.lean", src_dir="lean/Koan/", lean_root="lean/"
        )

    def run_it(self, write, files):
        err = io.StringIO()
        status = run(self.root, write, err, files=files, targets=[self.target])
        return status, err.getvalue()

    def test_write_then_check_passes(self):
        (self.root / "lean").mkdir()
        self.assertEqual(self.run_it(True, ["lean/Koan/A.lean"]), (0, ""))
        self.assertEqual(self.run_it(False, ["lean/Koan/A.lean"]), (0, ""))

    def test_stale_or_missing_file_fails_with_the_command(self):
        status, err = self.run_it(False, ["lean/Koan/A.lean"])
        self.assertEqual(status, 1)
        self.assertIn(
            "lean/Koan.lean is stale: run python3 scripts/lean_imports.py --write", err
        )
        (self.root / "lean").mkdir()
        (self.root / "lean/Koan.lean").write_text("import Koan.A\n")
        self.assertEqual(self.run_it(False, ["lean/Koan/A.lean"])[0], 1)

    def test_a_new_module_makes_the_file_stale(self):
        (self.root / "lean").mkdir()
        self.run_it(True, ["lean/Koan/A.lean"])
        self.assertEqual(
            self.run_it(False, ["lean/Koan/A.lean", "lean/Koan/B.lean"])[0], 1
        )


class Tracked(unittest.TestCase):
    def test_lists_tracked_lean_files_that_exist(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        (root / "lean/Koan").mkdir(parents=True)
        for name in ("A.lean", "B.lean", "C.lean", "notes.md"):
            (root / "lean/Koan" / name).write_text("")
        subprocess.run(
            [
                "git",
                "-C",
                str(root),
                "add",
                "lean/Koan/A.lean",
                "lean/Koan/B.lean",
                "lean/Koan/notes.md",
            ],
            check=True,
        )
        (root / "lean/Koan/B.lean").unlink()
        self.assertEqual(tracked(root), ["lean/Koan/A.lean"])


if __name__ == "__main__":
    unittest.main()
