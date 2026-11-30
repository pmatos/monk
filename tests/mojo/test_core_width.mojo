"""Tests of the width changes `zext`, `sext` and `trunc`: the port of the
tests of funk's `dialects/core/width.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.types import int_type
from monk_ir.dialects.core.width import cast, width_changes
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.module import Module
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def types(
    attrs: List[Attr], operands: List[Type], results: List[Type]
) -> OpTypes:
    """The op instance used at these attributes and types."""
    return OpTypes(attrs.copy(), operands.copy(), results.copy())


def decode_error(spec: OpSpec, op: OpTypes) raises -> String:
    """Why `spec` does not decode `op`; raises if it decodes."""
    try:
        _ = spec.decode(spec.name, op)
    except e:
        return String(e)
    raise Error(String(spec.name, " decoded"))


def test_any_pair_of_widths_decodes_and_nothing_else_does() raises:
    var i8 = int_type(8)
    var i64 = int_type(64)
    var ptr = Type.word("ptr")
    var none = List[Attr]()
    for name in width_changes():
        var op = cast(name)
        var pairs: List[Tuple[Type, Type]] = [
            (i8.copy(), i8.copy()),
            (i8.copy(), i64.copy()),
            (i64.copy(), i8.copy()),
        ]
        for p in pairs:
            var t = types(none, [p[0].copy()], [p[1].copy()])
            assert_true(op.decode(op.name, t) == OpShape(), op.name)
        var one: List[Type] = [i8.copy()]
        var empty = List[Type]()
        var two: List[Type] = [i8.copy(), i8.copy()]
        var ptrs: List[Type] = [ptr.copy()]
        var bad: List[Tuple[List[Type], List[Type]]] = [
            (two.copy(), one.copy()),
            (empty.copy(), one.copy()),
            (one.copy(), empty.copy()),
            (one.copy(), two.copy()),
            (ptrs.copy(), one.copy()),
            (one.copy(), ptrs.copy()),
        ]
        for b in bad:
            var e = decode_error(op, types(none, b[0], b[1]))
            assert_true("takes one operand of an integer type" in e, e)
        var attrs: List[Attr] = [Attr.word("nuw"), Attr.int(1)]
        for a in attrs:
            var e = decode_error(op, types([a.copy()], one, one))
            assert_equal(e, String(op.name, " takes no attributes"))


def test_zext_and_sext_strictly_widen_and_trunc_strictly_narrows() raises:
    var m = Module()
    var cx = OpContext(m.symbols(), "f", List[Type]())
    var widths: List[Tuple[UInt32, UInt32]] = [
        (UInt32(1), UInt32(1)),
        (UInt32(8), UInt32(8)),
        (UInt32(1), UInt32(8)),
        (UInt32(8), UInt32(32)),
        (UInt32(32), UInt32(8)),
        (UInt32(64), UInt32(1)),
    ]
    for name in width_changes():
        var op = cast(name)
        for w in widths:
            var from_ = w[0]
            var to = w[1]
            var valid = to < from_ if name == "trunc" else from_ < to
            var t = types(List[Attr](), [int_type(from_)], [int_type(to)])
            var what = String(name, " from i", from_, " to i", to)
            var got: Optional[String] = None
            try:
                op.check(op.name, cx, t)
            except e:
                got = String(e)
            assert_equal(not got, valid, what)
            if case .Some(msg) = got:
                assert_true(
                    msg.endswith(String("not from i", from_, " to i", to)), msg
                )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
