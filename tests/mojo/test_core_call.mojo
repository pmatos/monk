"""Tests of `call`: the port of the tests of funk's `dialects/core/call.rs`."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.core.call import call
from monk_ir.dialects.core.types import int_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.registry.spec import OpShape, OpTypes


def decode(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) raises -> OpShape:
    """Decodes `call` at these attributes and types."""
    var spec = call()
    return spec.decode(
        spec.name, OpTypes(attrs.copy(), operands.copy(), results.copy())
    )


def decode_error(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) raises -> String:
    """Why `call` does not decode at these attributes and types; raises if
    it does."""
    try:
        _ = decode(attrs, operands, results)
    except e:
        return String(e)
    raise Error("call decoded")


def test_call_decodes_at_any_core_types_as_the_spec_reads_it() raises:
    var f: List[Attr] = [Attr.sym("f")]
    var i1 = int_type(1)
    var i7 = int_type(7)
    var ptr = Type.word("ptr")
    var empty = List[Type]()
    var ones: List[Type] = [i1.copy()]
    var pair: List[Type] = [i7.copy(), i1.copy()]
    var nine = List[Type](length=9, fill=i7.copy())
    var ptrs: List[Type] = [ptr.copy()]
    var cases: List[Tuple[List[Type], List[Type]]] = [
        (empty.copy(), empty.copy()),
        (ones.copy(), empty.copy()),
        (empty.copy(), pair.copy()),
        (nine.copy(), ptrs.copy()),
    ]
    for c in cases:
        var shape = decode(f, c[0], c[1])
        assert_true(shape.symbols == ["f"])
        assert_true(shape.callee_refs == [0])
        assert_true(not shape.terminator and shape.successors == 0)
    var quoted = decode([Attr.sym("1")], empty, empty)
    assert_true(quoted.symbols == ["1"])


def test_call_names_its_callee_by_one_symbol_and_uses_core_types() raises:
    var i8 = int_type(8)
    var one: List[Type] = [i8.copy()]
    var empty = List[Type]()
    var attr_lists: List[List[Attr]] = [
        List[Attr](),
        [Attr.word("f")],
        [Attr.string("f")],
        [Attr.sym("f"), Attr.sym("g")],
        [Attr.sym("f"), Attr.word("nsw")],
    ]
    for attrs in attr_lists:
        var why = decode_error(attrs, one, empty)
        assert_true(why.startswith("call takes its callee's symbol"), why)
    var f: List[Attr] = [Attr.sym("f")]
    var tok = Type.word("toy.tok")
    var why = decode_error(f, [i8.copy(), tok.copy()], empty)
    assert_equal(why, "call passes values of core types, not toy.tok")
    why = decode_error(f, empty, [i8.copy(), tok.copy()])
    assert_equal(why, "call defines values of core types, not toy.tok")


def byval(i: Int, layout: String) -> Attr:
    """The call's marker `byval(i, @layout)`."""
    return Attr.app("byval", [Attr.int(Int128(i)), Attr.sym(layout)])


def test_call_reads_byval_markers_after_its_callee() raises:
    var ptr = Type.word("ptr")
    var two: List[Type] = [ptr.copy(), ptr.copy()]
    var empty = List[Type]()
    var marked: List[Attr] = [Attr.sym("printf"), byval(1, "pair")]
    var shape = decode(marked, two, [int_type(32)])
    assert_true(shape.symbols == ["printf"])
    var twice: List[Attr] = [Attr.sym("f"), byval(0, "a"), byval(1, "b")]
    assert_true(decode(twice, two, empty).symbols == ["f"])
    var bad: List[List[Attr]] = [
        [Attr.sym("f"), byval(-1, "pair")],
        [Attr.sym("f"), Attr.app("byval", [Attr.int(1)])],
        [Attr.sym("f"), Attr.app("byval", [Attr.sym("pair"), Attr.int(1)])],
        [Attr.sym("f"), Attr.app("sret", [Attr.int(0), Attr.sym("pair")])],
        [byval(0, "pair"), Attr.sym("f")],
    ]
    for attrs in bad:
        var why = decode_error(attrs, two, empty)
        assert_true(why.startswith("call takes its callee's symbol"), why)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
