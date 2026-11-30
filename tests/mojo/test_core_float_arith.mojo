"""The tests of funk's `dialects/core/float_arith.rs`."""

from std.testing import TestSuite

from monk_ir.dialects.core.float_arith import float_arith_ops, float_arith_table
from monk_ir.dialects.core.types import float_type
from monk_ir.ir.attr import Type
from rounding_check import assert_every_mode_decodes_and_only_rne_validates


def test_every_op_that_rounds_decodes_every_mode_and_validates_only_rne() raises:
    var specs = float_arith_ops()
    var table = float_arith_table()
    for i in range(len(table)):
        if not table[i][2]:
            continue
        var f = float_type(8, 23)
        var operands = List[Type]()
        for _ in range(table[i][1]):
            operands.append(f.copy())
        assert_every_mode_decodes_and_only_rne_validates(
            specs[i], operands, [f.copy()]
        )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
