"""Tests of monk_ir.dialects.core.control: the tests of funk's
`dialects/core/control.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.control import br, cond_br, unreachable
from monk_ir.dialects.core.types import int_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.registry.spec import OpSpec, OpTypes


def decode(
    spec: OpSpec, attrs: List[Attr], operands: List[Type], results: List[Type]
) -> String:
    """The successors of the op instance, or why it does not decode."""
    try:
        var shape = spec.decode(
            spec.name, OpTypes(attrs.copy(), operands.copy(), results.copy())
        )
        return String(shape.successors, " successors")
    except why:
        return String(why)


def test_branches_decode_as_the_spec_reads_them() raises:
    var i1 = int_type(1)
    var i8 = int_type(8)
    var ptr = Type.word("ptr")
    var one: List[Type] = [i1.copy()]
    var none = List[Type]()
    var no_attrs = List[Attr]()
    assert_equal(decode(br(), no_attrs, none, none), "1 successors")
    assert_equal(decode(cond_br(), no_attrs, one, none), "2 successors")
    assert_equal(decode(unreachable(), no_attrs, none, none), "0 successors")
    var pairs: List[Tuple[OpSpec, List[Type]]] = [
        (br(), none.copy()),
        (cond_br(), one.copy()),
        (unreachable(), none.copy()),
    ]
    for p in pairs:
        ref spec = p[0]
        var words = decode(spec, [Attr.word("nsw")], p[1], none)
        assert_equal(words, String(spec.name, " takes no attributes"))
        var result = decode(spec, no_attrs, p[1], one)
        assert_equal(result, String(spec.name, " defines no values"))
    assert_true(
        decode(br(), no_attrs, one, none).startswith("br takes no operands")
    )
    var why = decode(unreachable(), no_attrs, one, none)
    assert_equal(why, "unreachable takes no operands, not (i1)")
    var cases: List[List[Type]] = [
        List[Type](),
        [i8.copy()],
        [ptr.copy()],
        [i1.copy(), i1.copy()],
    ]
    for operands in cases:
        var w = decode(cond_br(), no_attrs, operands, none)
        assert_true(w.startswith("cond_br takes one operand"), w)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
