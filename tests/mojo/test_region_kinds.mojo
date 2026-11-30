"""Region kinds that a dialect registers (ADR-2026-11-10-1941), on the
same texts as `lean/KoanTest/RegionKinds.lean`. The port of funk's
`tests/region_kinds.rs`.

A test dialect named `toy` registers the kind `toy.graph`, whose rule asks
that a region hold exactly one block, and has two ops: `toy.run`, which
owns one region of the kind `toy.graph`, and `toy.free`, which owns one
region of the kind `toy.free`, which no dialect registers.
"""

from std.os import abort
from std.testing import assert_equal, assert_false, assert_true, TestSuite

from monk_ir.dialects.core.dialect import NAME as CORE_NAME
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.effects import Effects
from monk_ir.ir.module import Func
from monk_ir.registry.errors import RegistryError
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
from cases import assert_lines, messages_of, parse_or_fail, register_error


def owned_kind(name: String) -> String:
    """The kind of the region that the op `name` owns."""
    if name == "toy.run":
        return "toy.graph"
    return "toy.free"


def owner_decode(name: String, op: OpTypes) raises -> OpShape:
    """An op with no attributes, operands or results that owns one region
    of its kind."""
    if len(op.attrs) == 0 and len(op.operands) == 0 and len(op.results) == 0:
        var shape = OpShape()
        shape.regions.append(owned_kind(name))
        return shape^
    raise Error(String(name, " takes and gives nothing"))


def pure(name: String, op: OpTypes) -> Effects:
    """Every op of the dialect is pure."""
    return Effects.pure()


def one_block_check(
    name: String, cx: FuncContext, func: Func, region: Int
) raises:
    """The rule of the kind `name`: a region holds exactly one block."""
    var n = len(func.body.inner[region].blocks)
    if n != 1:
        raise Error(String("a region of ", name, " holds one block, not ", n))


def one_block(var name: String) -> RegionKindSpec:
    """The kind `name`, whose rule asks that a region hold exactly one
    block."""
    return RegionKindSpec(name^, one_block_check)


def toy() -> Dialect:
    """The test dialect `toy`."""
    return (
        Dialect("toy")
        .depends_on(CORE_NAME)
        .op(OpSpec("toy.run", owner_decode, pure))
        .op(OpSpec("toy.free", owner_decode, pure))
        .region_kind(one_block("toy.graph"))
    )


def registry() -> Registry:
    """The core and the test dialect."""
    var r = core_registry()
    try:
        r.register(toy())
    except e:
        abort(String("the toy dialect registers: ", e))
    return r^


def text(ops: List[String], set: Bool) -> String:
    """A module of one function whose entry block holds `ops`, then
    `ret`, with the dialect set `toy` when `set`."""
    var t = String()
    if set:
        t += "dialects toy\n\n"
    t += "func @f() {\n^entry:\n"
    for op in ops:
        t += op
        t += "\n"
    t += "  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
    return t^


def owner(name: String, kind: String, blocks: List[String]) -> String:
    """An op that owns one region whose blocks are `blocks`, each one
    `ret`, written with the kind word `kind`."""
    var t = String("  ", name, " {", kind, "\n")
    for l in blocks:
        t += String("    ^", l, ":\n      ret @0\n")
    t += "  } @0"
    return t^


def messages(text: String) raises -> List[String]:
    """The messages of the diagnostics of a text, which parses and prints
    as itself."""
    var reg = registry()
    var m = parse_or_fail(text, reg)
    assert_equal(print_module(m), text)
    return messages_of(verify(m, reg))


def test_an_op_owns_regions_of_the_kinds_that_its_registration_states() raises:
    assert_lines(
        messages(text([owner("toy.run", " toy.graph", ["g"])], True)), []
    )
    assert_lines(
        messages(text([owner("toy.run", "", ["g"])], True)),
        [
            "the regions of toy.run are not of the kinds that its registration"
            " states"
        ],
    )
    assert_lines(
        messages(text([owner("toy.run", " toy.free", ["g"])], True)),
        [
            (
                "a region of toy.run is of kind toy.free, which no dialect"
                " registers"
            ),
            (
                "the regions of toy.run are not of the kinds that its"
                " registration states"
            ),
        ],
    )
    assert_lines(
        messages(text([owner("toy.free", " toy.free", ["g"])], True)),
        [
            "a region of toy.free is of kind toy.free, which no dialect"
            " registers"
        ],
    )


def test_a_region_obeys_the_rule_of_its_kind() raises:
    assert_lines(
        messages(text([owner("toy.run", " toy.graph", ["g", "h"])], True)),
        [
            "a region of toy.run breaks the rule of its kind toy.graph: a"
            " region of toy.graph holds one block, not 2"
        ],
    )


def test_an_op_inside_a_region_obeys_the_general_rules() raises:
    var call = (
        "  toy.run { toy.graph\n    ^g:\n      call @nope @0\n      ret @0\n "
        " } @0"
    )
    assert_lines(
        messages(text([call], True)),
        [
            "op call refers to @nope, which names no function",
            (
                "call @nope passes () and defines (), but no function is named"
                " @nope"
            ),
        ],
    )
    var loc = "  toy.run { toy.graph\n    ^g:\n      ret @7\n  } @0"
    assert_lines(
        messages(text([loc], True)),
        ["location reference @7 is not in the location table"],
    )


def test_a_region_kind_joins_the_dialect_set() raises:
    var word = (
        "the function writes a word of the dialect toy, which the module's"
        " dialect set does not name"
    )
    var br = "  br { toy.graph\n    ^g:\n      ret @0\n  } @0"
    var ms = messages(text([br], False))
    var found = False
    for m in ms:
        if m == word:
            found = True
    assert_true(found, String(len(ms), " messages"))
    assert_lines(
        messages(text([owner("toy.run", " toy.graph", ["g"])], False)), [word]
    )


def test_a_kind_is_registered_once_under_its_dialect_name() raises:
    var r = core_registry()
    var outside = register_error(
        r,
        Dialect("toy")
        .depends_on(CORE_NAME)
        .region_kind(one_block("bit.graph")),
    )
    assert_true(
        outside
        == RegistryError(
            RegistryError.KIND_OUTSIDE_DIALECT, "toy", "bit.graph"
        ),
        String(outside),
    )
    var bare = register_error(r, Dialect("toy").region_kind(one_block("graph")))
    assert_equal(bare.kind, RegistryError.KIND_OUTSIDE_DIALECT, String(bare))
    var spaced = register_error(
        r, Dialect("toy").region_kind(one_block("toy. graph"))
    )
    assert_equal(spaced.kind, RegistryError.KIND_NOT_A_WORD, String(spaced))
    assert_equal(spaced.word, "toy. graph")
    assert_equal(String(spaced), 'region kind "toy. graph" is not a word')
    var fresh = Registry()
    var core_kind = register_error(
        fresh, Dialect(CORE_NAME).region_kind(one_block("graph"))
    )
    assert_true(
        core_kind
        == RegistryError(
            RegistryError.KIND_OUTSIDE_DIALECT, CORE_NAME, "graph"
        ),
        String(core_kind),
    )
    var twice = register_error(
        r,
        Dialect("toy")
        .region_kind(one_block("toy.graph"))
        .region_kind(one_block("toy.graph")),
    )
    assert_equal(twice.kind, RegistryError.DUPLICATE_KIND, String(twice))
    assert_equal(twice.word, "toy.graph")
    assert_equal(String(twice), "region kind toy.graph is already registered")
    assert_false(Bool(r.region_kind("toy.graph")))
    r.register(toy())
    assert_true(Bool(r.region_kind("toy.graph")))
    assert_false(Bool(r.region_kind("toy.free")))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
