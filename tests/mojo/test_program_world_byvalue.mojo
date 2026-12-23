"""Checks of the generated module that passes aggregates by value to and
from the world (#47, #53): each seed's module is valid and deterministic,
`@byvalue.send` takes one `byval` aggregate among its constants and
`@byvalue.fill` gives an `sret` one, the exported callbacks appear on
some seeds, and the stated results of each run are those that a reading
of its script gives: the answer to `send`, the caller's first field and
the bytes the world stores into `fill`'s slot, whose handle follows the
callback's slot when `@byvalue.build` runs. Some seeds call `send` or
`fill` through their `funcaddr`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.in_tree import in_tree
from monk_ir.generate.rng import Rng
from monk_ir.generate.world_byvalue import (
    BUILD,
    FILL,
    MAIN,
    PEEK,
    SEND,
    world_byvalue_program,
)
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Attr
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.module import Func, Item
from monk_ir.text.chars import print_symbol
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from generated import funcs, top_ops

comptime SEEDS = 200


def externs(items: List[Item]) -> List[Extern]:
    var out = List[Extern]()
    for item in items:
        match item:
            case .extern_(d):
                out.append(d.copy())
            case _:
                pass
    return out^


def layouts(items: List[Item]) -> List[Aggregate]:
    var out = List[Aggregate]()
    for item in items:
        match item:
            case .aggregate(a):
                out.append(a.copy())
            case _:
                pass
    return out^


def marked(attrs: List[List[Attr]], word: String) -> Int:
    """How many places of `attrs` carry the marker `word`."""
    var n = 0
    for place in attrs:
        for a in place:
            if a.app_args(word):
                n += 1
    return n


def indirect(f: Func, symbol: String) -> Bool:
    """Whether `f` takes the address of `symbol`, and calls it through a
    `call_indirect` of that address."""
    var name = Optional[String]()
    for op in top_ops(f):
        if op.name == "funcaddr" and op.attrs[0] == Attr.sym(symbol):
            name = op.results[0].name
        if op.name == "call_indirect" and name:
            if op.operands[0] == name.value():
                return True
    return False


def stored(line: StringSpan) raises -> Tuple[Int, String]:
    """The handle that the `store H O U...` action `line` writes, and its
    units read little-endian as a signed integer."""
    var words = line.split(" ")
    assert_equal(words[0], "store")
    var value = Int128(0)
    var n = len(words) - 3
    for j in range(n):
        var byte = Int128(atol(words[3 + j][byte=2:], 16))
        value |= byte << Int128(8 * j)
    var shift = Int128(128 - 8 * n)
    return (atol(words[1]), String((value << shift) >> shift))


def test_byvalue_modules_are_valid_and_deterministic() raises:
    var reg = in_tree()
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = world_byvalue_program(rng)
        assert_equal(len(verify(p.module, reg)), 0, String("seed ", seed))
        var again_rng = Rng(UInt64(seed))
        var again = world_byvalue_program(again_rng)
        assert_equal(print_module(p.module), print_module(again.module))
        assert_equal(p.sidecar(), again.sidecar())


def test_the_runs_state_what_their_scripts_give() raises:
    var peeks = 0
    var builds = 0
    var constants = 0
    var memory_class = 0
    var registers = 0
    var floats = 0
    var stores_over_copy = 0
    var sends = 0
    var fills = 0
    var main = print_symbol(String(MAIN))
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = world_byvalue_program(rng)
        var ls = layouts(p.module.items)
        assert_equal(len(ls), 2, String("seed ", seed))
        for a in ls:
            if a.size > 16:
                memory_class += 1
            else:
                registers += 1
            for f in a.fields:
                assert_true(f.ty.name != "ptr", String("seed ", seed))
                if f.ty.name == "f32" or f.ty.name == "f64":
                    floats += 1
        for d in externs(p.module.items):
            if d.name == SEND:
                assert_equal(marked(d.param_attrs, "byval"), 1)
                constants += len(d.params) - 1
            else:
                assert_equal(d.name, FILL)
                assert_equal(marked(d.result_attrs, "sret"), 1)
        var built = False
        for f in funcs(p.module):
            if f.name == MAIN:
                if indirect(f, SEND):
                    sends += 1
                if indirect(f, FILL):
                    fills += 1
            if f.name == PEEK:
                peeks += 1
            if f.name == BUILD:
                builds += 1
                built = True
        assert_equal(len(p.runs), 2, String("seed ", seed))
        assert_true(p.runs[0].args != p.runs[1].args, String("seed ", seed))
        for r in p.runs:
            assert_equal(r.func, main)
            var lines = r.world.split("\n")
            var bare = -1
            var reply = String()
            for i in range(len(lines)):
                if lines[i] == "answer":
                    bare = i
                elif lines[i].startswith("answer "):
                    reply = String(lines[i][byte=7:])
                elif lines[i].startswith("store 0 ") and bare < 0:
                    stores_over_copy += 1
            assert_true(bare > 0, String("seed ", seed))
            var values: List[String] = [reply, r.args[0]]
            for i in range(bare + 1, len(lines) - 1):
                var s = stored(lines[i])
                assert_equal(s[0], 2 if built else 1, String("seed ", seed))
                values.append(s[1])
            match r.expect.value().copy():
                case .values(vs):
                    assert_equal(len(vs), len(values), String("seed ", seed))
                    for i in range(len(vs)):
                        assert_equal(vs[i], values[i], String("seed ", seed))
                case _:
                    assert_true(False, String("seed ", seed))
    for count in [peeks, builds, sends, fills]:
        assert_true(
            count > SEEDS // 4 and count < SEEDS * 3 // 4, String(count)
        )
    for count in [constants, memory_class, registers, floats, stores_over_copy]:
        assert_true(count > SEEDS // 8, String(count))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
