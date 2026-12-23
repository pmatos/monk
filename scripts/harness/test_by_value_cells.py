"""Tests of the cells of the markers `byval` and `sret` (#53)."""

import unittest

import coverage
from by_value_cells import BY_VALUE, EXTERNAL, PARAMETER, PLACES, RESULT, by_value_table
from cells import Cell
from koantext import read_declared

TEXT = """aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, i64) {
}

extern @c_sum(%p: ptr byval(@pair)) -> i64 {
}

extern @c_make(%x: i64) -> ptr sret(@pair) {
}

func @sum(%p: ptr byval(@pair)) -> i64 {
^entry:
  %a: i64 = load nonatomic %p @0
  ret %a @0
}

func @make(%x: i64) -> ptr sret(@pair) {
^entry:
  %p: ptr = alloca stack i64 2 @0
  store nonatomic %x, %p @0
  ret %p @0
}

func @round(%x: i64) -> i64 {
^entry:
  %p: ptr = call @make %x @0
  %s: i64 = call @sum %p @0
  ret %s @0
}

func @away(%x: i64) -> i64 {
^entry:
  %p: ptr = call @c_make %x @0
  %s: i64 = call @c_sum %p @0
  ret %s @0
}

func @plain(%x: i64) -> i64 {
^entry:
  ret %x @0
}

locs {
  @0 = unknown
}
"""


def by_value(cells):
    return {c for c in cells if c.table == BY_VALUE}


def cell(marker, place):
    return Cell(BY_VALUE, marker, place, "")


class Tests(unittest.TestCase):
    def test_a_run_counts_the_markers_of_what_it_reaches(self):
        functions, declarations = read_declared(TEXT)
        for func, want in (
            ("@round", {cell("byval", PARAMETER), cell("sret", RESULT)}),
            ("@away", {cell("byval", EXTERNAL), cell("sret", EXTERNAL)}),
            ("@sum", {cell("byval", PARAMETER)}),
            ("@plain", set()),
        ):
            with self.subTest(func=func):
                found = coverage.exercised(functions, func, declarations)
                self.assertEqual(by_value(found), want)

    def test_the_table_has_a_cell_for_each_place_of_a_marker(self):
        rows = by_value_table(PLACES).rows
        self.assertEqual(
            [(r.op, r.key) for r in rows],
            [
                ("byval", PARAMETER),
                ("byval", EXTERNAL),
                ("sret", RESULT),
                ("sret", EXTERNAL),
            ],
        )
        self.assertEqual(len(by_value_table((PARAMETER, RESULT)).rows), 2)


if __name__ == "__main__":
    unittest.main()
