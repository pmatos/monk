"""Tests for scripts/suite_summary.py. Run: python scripts/test_suite_summary.py"""

import io
import os
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

from suite_summary import (
    harness,
    lean_counts,
    main,
    mojo_test,
    strip_lean,
)

MOJO = """\
Running 3 tests for tests/mojo/test_cli.mojo
    pass [ 0.005 ] a
--------
Summary [ 0.026 ] 3 tests run: \x1b[32m3 passed\x1b[0m , 0 failed , 0 skipped
Running 2 tests for tests/mojo/test_streams.mojo
    FAIL [ 0.003 ] b
--------
Summary [ 1.728 ] 2 tests run: 1 passed , 1 failed , 0 skipped
"""


class Summary(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.summary = self.tmp / "summary.md"
        self.enterContext(
            mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(self.summary)})
        )

    def run_main(self, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        with redirect_stdout(out):
            status = main(list(args))
        return status, out.getvalue()

    def test_mojo_test_sums_every_file(self):
        self.assertEqual(mojo_test(MOJO), [2, 5, 4, 1, 0])
        self.assertIsNone(mojo_test("error: use of unknown declaration\n"))

    def test_mojo_test_writes_the_summary(self):
        log = self.tmp / "mojo.log"
        log.write_text(MOJO, encoding="utf-8")
        status, out = self.run_main("mojo-test", str(log), "1")
        self.assertEqual(status, 0)
        self.assertIn(
            "Mojo tests: 2 test files, 5 tests run, 4 passed, 1 failed, 0 skipped\n",
            out,
        )
        self.assertIn("The Mojo tests exited with status 1.", out)
        text = self.summary.read_text(encoding="utf-8")
        self.assertIn("### Mojo tests\n", text)
        self.assertIn("| Test files | Tests run | Passed | Failed | Skipped |", text)
        self.assertIn("| 2 | 5 | 4 | 1 | 0 |", text)

    def test_a_passing_run_without_counts_fails(self):
        log = self.tmp / "mojo.log"
        log.write_text("nothing\n", encoding="utf-8")
        self.assertEqual(self.run_main("mojo-test", str(log), "0")[0], 1)
        status, out = self.run_main("mojo-test", str(log), "1")
        self.assertEqual(status, 0)
        self.assertIn("The Mojo tests exited with status 1.", out)

    def test_strip_lean_blanks_comments_and_literals(self):
        src = (
            "/- outer /- inner -/\n#guard 1 -/\n"
            '#guard s = "a /- b"\n'
            "def q := '\"' -- #guard\n"
            "theorem t' : x' = '/' := rfl\n"
            '/-- doc\ntheorem in a doc -/\nexample : "two\nlines" = "" := rfl\n'
        )
        out = strip_lean(src)
        self.assertEqual(out.count("\n"), src.count("\n"))
        self.assertEqual(out.splitlines()[1], "")
        self.assertEqual(out.splitlines()[2], "#guard s = ")
        self.assertEqual(out.splitlines()[3], "def q :=  ")
        self.assertEqual(out.splitlines()[4], "theorem t' : x' =  := rfl")
        self.assertEqual(out.splitlines()[5:], ["", "", "example : ", " =  := rfl"])

    def test_lean_counts_each_library(self):
        lean = self.tmp / "lean"
        (lean / "Koan").mkdir(parents=True)
        (lean / "KoanTest" / "Deep").mkdir(parents=True)
        (lean / ".lake" / "KoanTest").mkdir(parents=True)
        (lean / "Koan.lean").write_text("import Koan.A\n#guard true\n")
        (lean / "Koan" / "A.lean").write_text(
            "@[simp] theorem a : 1 = 1 := rfl\n  private theorem b : True := ⟨⟩\n"
        )
        (lean / "KoanTest" / "Deep" / "B.lean").write_text(
            "#guard_msgs in\n#eval 1\n  #guard 2 = 2\nexample : True := ⟨⟩\n"
            "-- #guard false\n/- theorem c -/\n#guard_expr 1 = 1\n"
        )
        (lean / ".lake" / "KoanTest" / "C.lean").write_text("#guard true\n")
        (lean / "lakefile.lean").write_text("#guard true\n")
        self.assertEqual(
            lean_counts(lean), [["Koan", 1, 0, 2, 0], ["KoanTest", 1, 1, 0, 1]]
        )
        status, out = self.run_main("lean", str(lean))
        self.assertEqual(status, 0)
        self.assertIn(
            "Lean checks that building lean/ ran: KoanTest: 1 #guard,"
            " 1 #guard_msgs, 0 theorems, 1 examples\n",
            out,
        )
        self.assertIn(
            "| :-- | --: | --: | --: | --: |\n| Koan | 1 | 0 | 2 | 0 |",
            self.summary.read_text(),
        )

    def test_harness_reads_its_last_count_line(self):
        text = "passed  a: b\n1 checks: 1 passed, 0 failed, 0 invalid\n"
        text += "20818 checks: 20816 passed, 1 failed, 1 invalid\n"
        self.assertEqual(harness(text), [20818, 20816, 1, 1])
        log = self.tmp / "harness.log"
        log.write_text(text, encoding="utf-8")
        status, out = self.run_main("harness", str(log), "1", "0")
        self.assertEqual(status, 0)
        self.assertIn(
            "20,818 checks, 20,816 passed, 1 failed, 1 invalid,"
            " passed invalid-verdict fixture\n",
            out,
        )
        self.assertIn("The harness exited with status 1.", out)

    def test_harness_without_counts(self):
        log = self.tmp / "harness.log"
        log.write_text("harness: no such file\n", encoding="utf-8")
        self.assertEqual(self.run_main("harness", str(log), "0", "0")[0], 1)
        status, out = self.run_main("harness", str(log), "2", "1")
        self.assertEqual(status, 0)
        self.assertIn("failed invalid-verdict fixture", out)

    def test_counts_writes_one_row(self):
        status, out = self.run_main("counts", "Round trip", "texts=861", "result=ok")
        self.assertEqual(status, 0)
        self.assertEqual(out, "Round trip: 861 texts, ok result\n")
        self.assertIn(
            "| Texts | Result |\n| --: | --: |\n| 861 | ok |", self.summary.read_text()
        )

    def test_usage(self):
        out = io.StringIO()
        with mock.patch("sys.stderr", out):
            self.assertEqual(main(["counts", "Title"]), 2)
            self.assertEqual(main(["lean"]), 2)
        self.assertFalse(self.summary.exists())


if __name__ == "__main__":
    unittest.main()
