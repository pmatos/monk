"""Tests for funk_names.py, the renames from funk to monk (#1)."""

import unittest

from funk_names import to_funk, to_monk

RENAMED = {
    "fir": "koan",
    "a fir function": "a koan function",
    "tests/fir/add.fir": "tests/koan/add.koan",
    "FirSpec FirSpecSite FirRef FirTest FirCheck": "KoanSpec KoanSpecSite KoanRef KoanTest KoanCheck",
    "fir-ref fir_ref firspec firtext firs": "koan-ref koan_ref koanspec koantext koans",
    "firRef_parse G0.firRef_print firLine": "koanRef_parse G0.koanRef_print koanLine",
    "FIRSPEC_COMMIT FIR_REF": "KOANSPEC_COMMIT KOAN_REF",
    "_root_.Fir Fir.Text": "_root_.Koan Koan.Text",
    "funk build": "monk build",
    "Funk is a compiler": "Monk is a compiler",
    "FUNK_TESTFLOAT_CACHE": "MONK_TESTFLOAT_CACHE",
    "__funk_rt_out __funk_start funk_ir funk-x86-64": "__monk_rt_out __monk_start monk_ir monk-x86-64",
    ".Lfunk_libc": ".Lmonk_libc",
    "a\\nfunk_test_calls_c\\tfunk_test_libc\\nFIR_REF": "a\\nmonk_test_calls_c\\tmonk_test_libc\\nKOAN_REF",
}

KEPT = [
    "first firsts FIRST firstDisallowed depth-first swap_first",
    "Fires lift_of_not_fires confirm confirmed confirms",
    '"Fira Code"',
    "funky",
]


class RenameTest(unittest.TestCase):
    def test_renames(self):
        for funk, monk in RENAMED.items():
            with self.subTest(funk=funk):
                self.assertEqual(to_monk(funk), monk)
                self.assertEqual(to_funk(monk), funk)

    def test_keeps_other_words(self):
        for text in KEPT:
            with self.subTest(text=text):
                self.assertEqual(to_monk(text), text)


if __name__ == "__main__":
    unittest.main()
