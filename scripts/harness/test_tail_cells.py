"""Tests of the cells of the tail calls `tail_call` and
`tail_call_indirect` (#54)."""

import unittest

import cells
import coverage
from cells import Cell, CellError, of_op
from koantext import Op, read

DIRECT = Cell("tail_calls", "tail_call", "", "")
INDIRECT = Cell("tail_calls", "tail_call_indirect", "", "")

TEXT = """func @leaf(%n: i64) -> i64 {
^entry:
  ret %n @0
}

func @hop(%n: i64) -> i64 {
^entry:
  tail_call @leaf %n @0
}

locs {
  @0 = unknown
}
"""


class Tests(unittest.TestCase):
    def test_a_tail_call_is_one_cell_whatever_it_passes(self):
        for op, cell in (
            (Op("tail_call", ("@f",), (), (), ()), DIRECT),
            (Op("tail_call", ("@g",), ("i64", "ptr", "f32"), (), ()), DIRECT),
            (Op("tail_call_indirect", ("params()",), ("ptr",), (), ()), INDIRECT),
            (
                Op("tail_call_indirect", ("params(i8)",), ("ptr", "i8"), (), ()),
                INDIRECT,
            ),
        ):
            with self.subTest(op=op):
                self.assertEqual(of_op(op), {cell})

    def test_a_tail_call_that_defines_a_value_is_not_a_cell(self):
        with self.assertRaises(CellError):
            of_op(Op("tail_call", ("@f",), (), ("i64",), ()))

    def test_only_the_interpreter_side_covers_tail_calls(self):
        sides = {side.name: side for side in coverage.SIDES}
        self.assertFalse(sides["differential"].tail_calls)
        self.assertTrue(sides["interpreter"].tail_calls)
        found = cells.cells((8,), offsets=(8,), tail_calls=True)
        self.assertEqual(
            [c for c in found if c.table == "tail_calls"], [DIRECT, INDIRECT]
        )
        self.assertFalse(
            any(c.table == "tail_calls" for c in cells.cells((8,), offsets=(8,)))
        )

    def test_a_tail_call_credits_its_callee(self):
        functions = read(TEXT)
        self.assertEqual(functions["@hop"].callees(), {"@leaf"})
        self.assertIn("@leaf", coverage.reachable(functions, "@hop", set()))

    def test_the_matrix_shows_the_cells(self):
        self.assertEqual(coverage.show(DIRECT), "tail_call")
        self.assertEqual(coverage.show(INDIRECT), "tail_call_indirect")


if __name__ == "__main__":
    unittest.main()
