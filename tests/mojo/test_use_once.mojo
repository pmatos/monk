"""A test-only dialect with a use-once rule, registered from outside
`monk_ir`: the result of `toy.once` is used exactly once in its function,
by an op of any dialect, or by a branch that passes it to a block. No rule
of one op can state that, so it is a `FuncSpec`.

The cases are in `tests/dialects/use-once.cases`, and
`lean/KoanTest/UseOnce.lean` reads the same file, so the two validators
agree on each of them. The port of funk's `tests/use_once.rs`.
"""

from std.os import abort
from std.testing import assert_equal, assert_false, assert_true, TestSuite

from monk_ir.dialects.core.dialect import NAME as CORE_NAME
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_width
from monk_ir.effects import Effects
from monk_ir.ir.body import ROOT, Body, Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func
from monk_ir.registry.registry import Dialect, Registry
from monk_ir.registry.spec import (
    FuncContext,
    FuncSpec,
    OpShape,
    OpSpec,
    OpTypes,
)
from monk_ir.verify.module import verify
from cases import Case, parse_or_fail, read_cases, shown

comptime CASES = "tests/dialects/use-once.cases"
"""The shared cases."""


def decode_once(name: String, op: OpTypes) raises -> OpShape:
    """`toy.once` takes nothing and gives one integer."""
    if (
        len(op.attrs) == 0
        and len(op.operands) == 0
        and len(op.results) == 1
        and int_width(op.results[0])
    ):
        return OpShape()
    raise Error("toy.once takes nothing and gives one integer")


def decode_sink(name: String, op: OpTypes) raises -> OpShape:
    """`toy.sink` takes one integer and gives nothing."""
    if (
        len(op.attrs) == 0
        and len(op.operands) == 1
        and len(op.results) == 0
        and int_width(op.operands[0])
    ):
        return OpShape()
    raise Error("toy.sink takes one integer and gives nothing")


def pure(name: String, op: OpTypes) -> Effects:
    """Every op of the dialect is pure."""
    return Effects.pure()


def ops(body: Body) -> List[Op]:
    """Every op of the body's blocks, at any depth, in the order funk's
    `ops` gives them."""
    var out = List[Op]()
    # The blocks still to walk, as (region, block), the next one last.
    var pending = List[Tuple[Int, Int]]()
    for b in range(len(body.blocks) - 1, -1, -1):
        pending.append((ROOT, b))
    while len(pending) > 0:
        var p = pending.pop()
        var block = body.block_at(p[0], p[1])
        for op in block.ops:
            out.append(op.copy())
            for k in range(len(op.regions) - 1, -1, -1):
                var r = op.regions[k]
                for b in range(len(body.inner[r].blocks) - 1, -1, -1):
                    pending.append((r, b))
    return out^


def use_once(cx: FuncContext, func: Func) raises:
    """The result of each `toy.once` is used exactly once."""
    var all = ops(func.body)
    for o in all:
        if o.name != "toy.once":
            continue
        for d in o.results:
            var uses = 0
            for user in all:
                for x in user.operands:
                    if x == d.name:
                        uses += 1
                for s in user.succs:
                    for x in s.args:
                        if x == d.name:
                            uses += 1
            if uses != 1:
                raise Error(
                    String(
                        "%",
                        d.name,
                        " is used ",
                        uses,
                        " times, and must be used exactly once",
                    )
                )


def registry() -> Registry:
    """The core and the use-once dialect."""
    var r = core_registry()
    try:
        r.register(
            Dialect("toy")
            .depends_on(CORE_NAME)
            .op(OpSpec("toy.once", decode_once, pure))
            .op(OpSpec("toy.sink", decode_sink, pure))
            .func_rule(FuncSpec(use_once))
        )
    except e:
        abort(String("the use-once dialect registers: ", e))
    return r^


def cases() raises -> List[Case]:
    """The shared cases."""
    return read_cases(CASES)


def test_the_shared_cases_are_all_read() raises:
    var cs = cases()
    assert_equal(len(cs), 9)
    var accepted = 0
    for c in cs:
        if c.accept():
            accepted += 1
    assert_equal(accepted, 4)


def test_the_verifier_runs_the_function_rule_and_reports_where() raises:
    var reg = registry()
    for c in cases():
        var m = parse_or_fail(c.text, reg, c.name)
        var ds = verify(m, reg)
        if c.accept():
            assert_equal(len(ds), 0, String(c.name, ": ", shown(ds)))
        else:
            assert_equal(len(ds), 1, String(c.name, ": ", shown(ds)))
            ref d = ds[0]
            assert_true(
                "must be used exactly once" in d.message,
                String(c.name, ": ", d),
            )
            assert_true(
                d.func and d.func.value() == "f", String(c.name, ": ", d)
            )
            assert_true(
                d.block and d.block.value() == "entry", String(c.name, ": ", d)
            )
            assert_false(Bool(d.op), String(c.name, ": ", d))
            assert_true(
                d.loc and d.loc.value() == LocRef(1), String(c.name, ": ", d)
            )


def test_the_core_dialect_alone_has_no_function_rule() raises:
    assert_equal(len(core_registry().func_rules), 0)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
