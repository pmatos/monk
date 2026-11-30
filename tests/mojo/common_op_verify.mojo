"""The verifier on one op that a builder made: a function whose entry
block holds a constant, the op under test at index 1, and `ret %a`. The op
tests of each core family share it. The port of funk's
`crates/funk-ir/tests/common/op_verify.rs`."""

from std.testing import assert_equal, assert_true

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.module import verify

comptime L = LocRef(5)
"""The location reference of the op under test, `@5`."""


def verify_in(
    params: List[Tuple[String, Type]], constant: String, var op: Op
) -> List[Diagnostic]:
    """The diagnostics of `@f` with the parameters `params` and one `i32`
    result, whose entry block holds `%constant: i32 = const 1`, `op` at
    index 1, and `ret %a`."""
    var k = (
        Op("const", LocRef(0)).attr(Attr.int(1)).result(constant, int_type(32))
    )
    var f = Func("f")
    for p in params:
        f = f^.param(p[0], p[1].copy())
    f = f^.result(int_type(32)).block(
        Block("entry").op(k^).op(op^).op(Op("ret", LocRef(0)).operand("a"))
    )
    var m = Module()
    _ = m.locs.push(Location.unknown())
    _ = m.locs.insert(L, Location.name("here"))
    return verify(m^.func(f^), core_registry())


def rejected_at(ds: List[Diagnostic], head: String, needle: String) raises:
    """Asserts that `ds` is one diagnostic at the op under test and its
    location, which starts with `head` and holds `needle`."""
    var shown = String()
    for d in ds:
        shown += String(d, "\n")
    assert_equal(len(ds), 1, shown)
    ref d = ds[0]
    assert_true(d.message.startswith(head), String(d))
    assert_true(needle in d.message, String(d, " lacks ", needle))
    assert_true(
        d.func == Optional(String("f"))
        and d.block == Optional(String("entry"))
        and d.op == Optional(1)
        and d.loc == Optional(L),
        String(d),
    )
    assert_equal(String(d), String("@f ^entry op 1 at @5: ", d.message))


def verify_op(var op: Op) -> List[Diagnostic]:
    """The diagnostics of `@f(%a: i32, %b: i64, %p: ptr) -> i32`, whose
    entry block holds a constant `%c: i32`, `op` at index 1, and `ret %a`:
    the function that most families test their ops in."""
    var params: List[Tuple[String, Type]] = [
        (String("a"), int_type(32)),
        (String("b"), int_type(64)),
        (String("p"), ptr_type(0)),
    ]
    return verify_in(params, "c", op^)


def rejected_at_op(var op: Op, needle: String) raises:
    """Asserts that the verifier rejects `op`, in `verify_op`'s function,
    with one diagnostic at the op and its location, for a reason that holds
    `needle`."""
    var head = String("op ", op.name, " does not match its registration")
    rejected_at(verify_op(op^), head, needle)


def built(
    op: String, attrs: List[Attr], operands: List[String], results: List[Type]
) -> Op:
    """`op` with these attributes, these operands and results of these
    types, at `@5`."""
    var o = Op(op, L)
    for a in attrs:
        o = o^.attr(a.copy())
    for x in operands:
        o = o^.operand(x)
    for k in range(len(results)):
        o = o^.result(String("r", k), results[k].copy())
    return o^


def words(ws: List[String]) -> List[Attr]:
    """Each of `ws` as a word attribute."""
    var out = List[Attr]()
    for w in ws:
        out.append(Attr.word(w))
    return out^
