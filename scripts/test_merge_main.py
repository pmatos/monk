"""Tests for scripts/merge_main.py. Run: python scripts/test_merge_main.py"""

import io
import subprocess
import tempfile
import unittest
from pathlib import Path

from merge_main import (
    Stale,
    repin,
    resolve,
    same_but_fingerprints,
    stale_pins,
    take_main_fingerprints,
)


def pin(names, value):
    return f':::readable {names} (fingerprint := "{value}")\n'


def conflict(ours, theirs, base=None):
    text = "<<<<<<< HEAD\n" + "".join(ours)
    if base is not None:
        text += "||||||| base\n" + "".join(base)
    return text + "=======\n" + "".join(theirs) + ">>>>>>> origin/main\n"


class SameButFingerprints(unittest.TestCase):
    def test_only_the_value_differs(self):
        self.assertTrue(
            same_but_fingerprints([pin("Koan.A", "1")], [pin("Koan.A", "2")])
        )

    def test_moduledocs_pin(self):
        ours = [':::moduleDocs (fingerprint := "1")\n']
        theirs = [':::moduleDocs (fingerprint := "2")\n']
        self.assertTrue(same_but_fingerprints(ours, theirs))

    def test_names_differ(self):
        self.assertFalse(
            same_but_fingerprints([pin("Koan.A", "1")], [pin("Koan.A Koan.B", "2")])
        )

    def test_prose_differs(self):
        ours = [pin("Koan.A", "1"), "It adds.\n"]
        theirs = [pin("Koan.A", "2"), "It subtracts.\n"]
        self.assertFalse(same_but_fingerprints(ours, theirs))

    def test_line_counts_differ(self):
        self.assertFalse(
            same_but_fingerprints([pin("Koan.A", "1")], [pin("Koan.A", "2"), "\n"])
        )

    def test_equal_sides_are_not_a_fingerprint_conflict(self):
        self.assertFalse(
            same_but_fingerprints([pin("Koan.A", "1")], [pin("Koan.A", "1")])
        )


class TakeMainFingerprints(unittest.TestCase):
    def test_takes_mains_side(self):
        text = "a\n" + conflict([pin("Koan.A", "1")], [pin("Koan.A", "2")]) + "b\n"
        self.assertEqual(
            take_main_fingerprints(text), ("a\n" + pin("Koan.A", "2") + "b\n", 1, 0)
        )

    def test_ignores_the_base_of_a_diff3_conflict(self):
        text = conflict(
            [pin("Koan.A", "1")], [pin("Koan.A", "2")], base=[pin("Koan.A", "0")]
        )
        self.assertEqual(take_main_fingerprints(text), (pin("Koan.A", "2"), 1, 0))

    def test_keeps_a_conflict_in_prose_as_it_was(self):
        prose = conflict(["It adds.\n"], ["It subtracts.\n"])
        text = conflict([pin("Koan.A", "1")], [pin("Koan.A", "2")]) + prose
        self.assertEqual(
            take_main_fingerprints(text), (pin("Koan.A", "2") + prose, 1, 1)
        )

    def test_no_conflict_is_unchanged(self):
        self.assertEqual(take_main_fingerprints("a\nb\n"), ("a\nb\n", 0, 0))

    def test_unterminated_conflict_is_left(self):
        text = "<<<<<<< HEAD\n" + pin("Koan.A", "1") + "=======\n"
        self.assertEqual(take_main_fingerprints(text), (text, 0, 1))


def git(root, *args):
    return subprocess.run(
        ["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@t", *args],
        check=False,
        capture_output=True,
        text=True,
    )


class Resolve(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        git(self.root, "init", "-q", "-b", "main")
        self.write("docs/spec/KoanSpec/A.lean", pin("Koan.A", "0") + "Prose.\n")
        self.write("docs/b.md", "one\n")
        git(self.root, "add", ".")
        git(self.root, "commit", "-q", "-m", "base")
        git(self.root, "checkout", "-q", "-b", "pr")
        self.write("docs/spec/KoanSpec/A.lean", pin("Koan.A", "1") + "Prose.\n")
        self.write("docs/b.md", "two\n")
        git(self.root, "commit", "-q", "-am", "pr")
        git(self.root, "checkout", "-q", "main")
        self.write("docs/spec/KoanSpec/A.lean", pin("Koan.A", "2") + "Prose.\n")
        git(self.root, "commit", "-q", "-am", "main")
        git(self.root, "checkout", "-q", "pr")

    def write(self, path, text):
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text(text)

    def resolve(self):
        out, err = io.StringIO(), io.StringIO()
        return resolve(self.root, out, err), out.getvalue()

    def test_resolves_and_stages_a_fingerprint_conflict(self):
        git(self.root, "merge", "-q", "main")
        status, out = self.resolve()
        self.assertEqual(status, 0, out)
        self.assertIn("took main's fingerprints in 1 conflict(s)", out)
        text = (self.root / "docs/spec/KoanSpec/A.lean").read_text()
        self.assertEqual(text, pin("Koan.A", "2") + "Prose.\n")
        self.assertEqual(
            git(self.root, "diff", "--name-only", "--diff-filter=U").stdout, ""
        )

    def test_lists_a_conflict_left_for_a_person(self):
        git(self.root, "checkout", "-q", "main")
        self.write("docs/b.md", "three\n")
        git(self.root, "commit", "-q", "-am", "main b")
        git(self.root, "checkout", "-q", "pr")
        git(self.root, "merge", "-q", "main")
        status, out = self.resolve()
        self.assertEqual(status, 1)
        self.assertIn("Conflicts left for you to resolve:\n  docs/b.md\n", out)
        self.assertNotIn("A.lean", out.split("left for you")[1])

    def test_nothing_to_resolve(self):
        self.assertEqual(self.resolve(), (0, "no conflicts to resolve\n"))


READABLE_ERROR = (
    "error: ././././KoanSpec/Core/A.lean:4:58: the Lean that this readable block "
    'explains has changed: its fingerprint is now "22", and the block was checked '
    'against "11". Read the block again against the Lean, correct it, then set '
    '(fingerprint := "22").\n  Koan.A : Nat\n'
)
MODULE_ERROR = (
    "error: KoanSpec/Chapters/Core.lean:9:0: Koan.Core.A: the Lean under its module "
    'docs has changed: KoanSpec.Core.A pins "33", and the fingerprint is now "44". '
    "Read the /-! -/ docs of the module again against the Lean, correct them, then "
    'set (fingerprint := "44") in the moduleDocs directive of KoanSpec.Core.A.\n'
)


class Fingerprints(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.doc = self.root / "docs/spec/KoanSpec/Core/A.lean"
        self.doc.parent.mkdir(parents=True)
        self.doc.write_text(
            ':::moduleDocs (fingerprint := "33")\n\n'
            "Text.\n" + pin("Koan.A", "11") + "Prose.\n"
        )

    def test_reads_both_kinds_of_stale_pin(self):
        err = io.StringIO()
        found = stale_pins(self.root, READABLE_ERROR + MODULE_ERROR, err)
        self.assertEqual(
            found,
            [
                Stale("docs/spec/KoanSpec/Core/A.lean", 4, "11", "22"),
                Stale("docs/spec/KoanSpec/Core/A.lean", None, "33", "44"),
            ],
        )
        self.assertEqual(err.getvalue(), "")

    def test_reads_leans_own_error_format(self):
        log = READABLE_ERROR.replace("error: ././././", "").replace(
            ":4:58: ", ":4:58: error: "
        )
        found = stale_pins(self.root, log, io.StringIO())
        self.assertEqual(
            found, [Stale("docs/spec/KoanSpec/Core/A.lean", 4, "11", "22")]
        )

    def test_a_pin_reported_twice_is_read_once(self):
        found = stale_pins(self.root, READABLE_ERROR + READABLE_ERROR, io.StringIO())
        self.assertEqual(len(found), 1)

    def test_repins_and_asks_for_a_reading(self):
        out, err = io.StringIO(), io.StringIO()
        found = stale_pins(self.root, READABLE_ERROR + MODULE_ERROR, err)
        self.assertEqual(repin(self.root, found, out, err), 0, err.getvalue())
        self.assertEqual(
            self.doc.read_text(),
            ':::moduleDocs (fingerprint := "44")\n\nText.\n'
            + pin("Koan.A", "22")
            + "Prose.\n",
        )
        self.assertIn(
            'A.lean:4: readable block pinned to "22": read it again', out.getvalue()
        )
        self.assertIn('A.lean:1: moduleDocs directive pinned to "44"', out.getvalue())

    def test_refuses_a_line_that_does_not_hold_the_old_pin(self):
        err = io.StringIO()
        status = repin(
            self.root,
            [Stale("docs/spec/KoanSpec/Core/A.lean", 4, "99", "22")],
            io.StringIO(),
            err,
        )
        self.assertEqual(status, 1)
        self.assertIn('no single pin of "99" to change', err.getvalue())
        self.assertIn(pin("Koan.A", "11"), self.doc.read_text())

    def test_unknown_file_is_reported(self):
        err = io.StringIO()
        log = READABLE_ERROR.replace("Core/A.lean", "Core/Gone.lean")
        self.assertEqual(stale_pins(self.root, log, err), [])
        self.assertIn("cannot find", err.getvalue())

    def test_empty_log(self):
        out = io.StringIO()
        self.assertEqual(
            repin(
                self.root, stale_pins(self.root, "", io.StringIO()), out, io.StringIO()
            ),
            0,
        )
        self.assertIn("names no stale fingerprint", out.getvalue())


if __name__ == "__main__":
    unittest.main()
