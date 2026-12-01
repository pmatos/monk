"""Tests of `symbol_addr.mojo`, `global_addr.mojo` and `func_addr.mojo`:
the port of the tests of funk's `dialects/core/symbol_addr.rs`,
`global_addr.rs` and `func_addr.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_raises,
    assert_true,
)

from monk_ir.dialects.core.func_addr import funcaddr
from monk_ir.dialects.core.global_addr import globaladdr
from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.effects import Effects
from monk_ir.ir.attr import Attr, Type
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes


def decode_error(spec: OpSpec, op: OpTypes) -> String:
    """Why `op` does not decode as `spec`, or the empty string when it
    does."""
    try:
        _ = spec.decode(spec.name, op)
    except e:
        return String(e)
    return ""


def decode(
    spec: OpSpec, attrs: List[Attr], operands: List[Type], results: List[Type]
) -> String:
    """Decodes `attrs`, `operands` and `results` as the op `spec`."""
    return decode_error(
        spec, OpTypes(attrs.copy(), operands.copy(), results.copy())
    )


def shared_rules(spec: OpSpec, s: String) raises:
    """Checks what both ops share, for the op `spec` and a symbol `s` of the
    item it names: a pointer result decodes in every memory, every other
    shape and list of attributes does not, and the op is pure."""
    var name = spec.name
    for n in [UInt32(0), UInt32(1), UInt32(7)]:
        assert_equal(decode(spec, [Attr.sym(s)], [], [ptr_type(n)]), "")
    var p = ptr_type(0)
    var i64 = int_type(64)
    var operands: List[List[Type]] = [[], [], [], [p.copy()], [i64.copy()]]
    var results: List[List[Type]] = [
        [i64.copy()],
        [],
        [p.copy(), p.copy()],
        [p.copy()],
        [p.copy()],
    ]
    for i in range(len(operands)):
        var e = decode(spec, [Attr.sym(s)], operands[i], results[i])
        assert_true(e.startswith(String(name, " takes no operands")), e)
    var attrs: List[List[Attr]] = [
        [],
        [Attr.sym(s), Attr.sym("other")],
        [Attr.sym(s), Attr.int(0)],
        [Attr.int(0)],
        [Attr.word(s)],
    ]
    for i in range(len(attrs)):
        var e = decode(spec, attrs[i], [], [p.copy()])
        assert_true(e.startswith(String(name, " takes one attribute")), e)
    var op = OpTypes([Attr.sym(s)], List[Type](), [p.copy()])
    assert_equal(spec.effects(spec.name, op), Effects.pure())


def test_globaladdr_decodes_as_an_address_of_an_item_and_is_pure() raises:
    shared_rules(globaladdr(), "msg")


def test_funcaddr_decodes_as_an_address_of_an_item_and_is_pure() raises:
    shared_rules(funcaddr(), "f")


def test_funcaddr_refers_to_its_function() raises:
    var spec = funcaddr()
    var op = OpTypes([Attr.sym("f")], List[Type](), [ptr_type(0)])
    assert_true(spec.decode(spec.name, op).symbols == ["f"])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
