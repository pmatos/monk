"""Tests of the cell of inline assembly `asm` (#52)."""

import unittest

import cells
import coverage
from cells import Cell, CellError, of_op
from koantext import Op

CELL = Cell("assembly", "asm", "", "")


class Tests(unittest.TestCase):
    def test_an_asm_is_one_cell_whatever_it_holds(self):
        for op in (
            Op("asm", ('"host"', '""', '""', "clobbers()", "effects()"), (), (), ()),
            Op(
                "asm",
                ('"host"', '"mov $1, $0"', '"=r,r"', 'clobbers("cc")', "effects(all)"),
                ("i32", "ptr(17)"),
                ("i32", "f64"),
                (),
            ),
        ):
            with self.subTest(op=op):
                self.assertEqual(of_op(op), {CELL})

    def test_any_other_text_of_it_is_not_a_cell(self):
        for bad in [
            Op("asm", (), (), (), ()),
            Op("asm", ('"host"', '""', "clobbers()", "effects()"), (), (), ()),
            Op("asm", ("host", '""', '""', "clobbers()", "effects()"), (), (), ()),
            Op("asm", ('"host"', '""', '""', "effects()", "clobbers()"), (), (), ()),
        ]:
            with self.subTest(op=bad), self.assertRaises(CellError):
                of_op(bad)

    def test_only_the_interpreter_side_covers_assembly(self):
        sides = {side.name: side for side in coverage.SIDES}
        self.assertFalse(sides["differential"].assembly)
        self.assertTrue(sides["interpreter"].assembly)
        found = cells.cells((8,), offsets=(8,), assembly=True)
        self.assertEqual([c for c in found if c.table == "assembly"], [CELL])
        self.assertFalse(
            any(c.table == "assembly" for c in cells.cells((8,), offsets=(8,)))
        )

    def test_the_matrix_shows_the_cell(self):
        self.assertEqual(coverage.show(CELL), "asm")


if __name__ == "__main__":
    unittest.main()
