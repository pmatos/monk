"""A region kind whose ops are unordered (ADR-2026-11-10-1941), on the
shared cases of `tests/dialects/region-kinds.cases`, which
`lean/KoanTest/RegionKindCases.lean` reads too, so the two validators
agree on each of them and both print each case as itself. The port of
funk's `tests/region_kind_cases.rs`.

A test dialect named `toy` has the ops `toy.graph`, which owns one region
of the kind `toy.dataflow`, and `toy.node`, which takes any number of
values of one type `iN` and gives one of that type. The kind's rule asks
for one block with no arguments, whose ops are all `toy`'s, none a
terminator, and whose ops use only results of ops of the same block, in
any order, and the function's parameters.
"""

from std.collections import Set
from std.os import abort
from std.testing import assert_equal, assert_false, assert_true, TestSuite

from monk_ir.dialects.core.dialect import NAME as CORE_NAME
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_width
from monk_ir.effects import Effects
from monk_ir.ir.module import Func
from monk_ir.registry.registry import Dialect, Registry
from monk_ir.registry.spec import (
    FuncContext,
    OpShape,
    OpSpec,
    OpTypes,
    RegionKindSpec,
)
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from cases import (
    Case,
    assert_lines,
    find_case,
    messages_of,
    parse_or_fail,
    read_cases,
    shown,
)

comptime CASES = "tests/dialects/region-kinds.cases"
"""The shared cases."""

comptime BREAKS = "breaks the rule of its kind toy.dataflow"
"""The words of the diagnostic for a region that breaks its kind's rule."""

comptime ACCEPT = 0
"""The verdict `accept`."""
comptime REJECT = 1
"""The verdict `reject`."""
comptime REJECT_BY_KIND = 2
"""The verdict `reject-by-kind`."""


def graph_decode(name: String, op: OpTypes) raises -> OpShape:
    """`toy.graph`: it takes and gives nothing, and owns one region of the
    kind `toy.dataflow`."""
    if len(op.attrs) == 0 and len(op.operands) == 0 and len(op.results) == 0:
        var shape = OpShape()
        shape.regions.append("toy.dataflow")
        return shape^
    raise Error("toy.graph takes and gives nothing")


def node_decode(name: String, op: OpTypes) raises -> OpShape:
    """`toy.node`: any number of values of one type `iN`, and one result
    of that type."""
    if len(op.attrs) == 0 and len(op.results) == 1 and int_width(op.results[0]):
        var same = True
        for t in op.operands:
            if t != op.results[0]:
                same = False
        if same:
            return OpShape()
    raise Error("toy.node takes values of its result's type iN")


def pure(name: String, op: OpTypes) -> Effects:
    """Every op of the dialect is pure."""
    return Effects.pure()


def dataflow_check(
    name: String, cx: FuncContext, func: Func, region: Int
) raises:
    """The kind `toy.dataflow`, whose ops are unordered."""
    ref r = func.body.inner[region]
    if len(r.blocks) != 1:
        raise Error(
            String("a dataflow region holds one block, not ", len(r.blocks))
        )
    ref block = r.blocks[0]
    if len(block.params) > 0:
        raise Error(String("^", block.label, " takes arguments"))
    for o in block.ops:
        if not o.name.startswith("toy."):
            raise Error(String(o.name, " is not an op of toy"))
    var defined = Set[String]()
    for o in block.ops:
        for d in o.results:
            defined.add(d.name)
    for d in func.params:
        defined.add(d.name)
    for o in block.ops:
        for x in o.operands:
            if x not in defined:
                raise Error(
                    String(
                        "%",
                        x,
                        (
                            " is neither a result of an op of the region nor a"
                            " parameter"
                        ),
                    )
                )


def registry() -> Registry:
    """The core and the test dialect."""
    var r = core_registry()
    try:
        r.register(
            Dialect("toy")
            .depends_on(CORE_NAME)
            .op(OpSpec("toy.graph", graph_decode, pure))
            .op(OpSpec("toy.node", node_decode, pure))
            .region_kind(RegionKindSpec("toy.dataflow", dataflow_check))
        )
    except e:
        abort(String("the toy dialect registers: ", e))
    return r^


def verdict(c: Case) raises -> Int:
    """The case's verdict."""
    if c.verdict == "accept":
        return ACCEPT
    if c.verdict == "reject":
        return REJECT
    if c.verdict == "reject-by-kind":
        return REJECT_BY_KIND
    raise Error(String(c.name, ": unknown verdict ", c.verdict))


def cases() raises -> List[Case]:
    """The shared cases, each with a known verdict."""
    var all = read_cases(CASES)
    for c in all:
        _ = verdict(c)
    return all^


def test_the_shared_cases_are_all_read() raises:
    var cs = cases()
    assert_equal(len(cs), 16)
    var accepted = 0
    var by_kind = 0
    for c in cs:
        var v = verdict(c)
        if v == ACCEPT:
            accepted += 1
        elif v == REJECT_BY_KIND:
            by_kind += 1
    assert_equal(accepted, 5)
    assert_equal(by_kind, 7)


def test_each_case_parses_prints_as_itself_and_gets_its_verdict() raises:
    var reg = registry()
    for c in cases():
        var m = parse_or_fail(c.text, reg, c.name)
        assert_equal(print_module(m), c.text, c.name)
        var ds = verify(m, reg)
        var by_kind = False
        for d in ds:
            if BREAKS in d.message:
                by_kind = True
        var v = verdict(c)
        var why = String(c.name, ": ", shown(ds))
        if v == ACCEPT:
            assert_true(len(ds) == 0, why)
        elif v == REJECT:
            assert_true(len(ds) > 0 and not by_kind, why)
        else:
            assert_true(by_kind, why)


def messages(
    reg: Registry, all: List[Case], name: String
) raises -> List[String]:
    """The messages of the diagnostics of the case named `name`."""
    var c = find_case(all, name)
    return messages_of(verify(parse_or_fail(c.text, reg, name), reg))


def unscoped(x: String) -> String:
    """Why a use of `%x` breaks the kind's rule."""
    return String(
        "%", x, " is neither a result of an op of the region nor a parameter"
    )


def test_a_region_that_breaks_the_kind_says_why() raises:
    var reg = registry()
    var all = cases()
    var prefix = (
        "a region of toy.graph breaks the rule of its kind toy.dataflow: "
    )
    var pairs: List[Tuple[String, String]] = [
        ("two-blocks", "a dataflow region holds one block, not 2"),
        ("a-block-argument", "^g takes arguments"),
        ("a-core-op-inside", "add is not an op of toy"),
        ("a-terminator-inside", "ret is not an op of toy"),
        ("a-use-of-a-value-of-the-body", unscoped("s")),
        ("a-use-of-another-graphs-node", unscoped("a")),
        ("a-use-of-the-outer-graphs-node", unscoped("a")),
    ]
    for pair in pairs:
        assert_lines(
            messages(reg, all, pair[0]), [String(prefix, pair[1])], pair[0]
        )


def test_a_value_of_a_region_is_not_in_scope_in_the_body() raises:
    # `lean/KoanTest/RegionKindCases.lean` pins the same words.
    assert_lines(
        messages(registry(), cases(), "a-use-of-a-node-in-the-body"),
        ["%a is defined inside a region, and is not in scope here"],
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
