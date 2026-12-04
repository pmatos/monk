"""Checks of the memory intrinsics and pointer exposure in generated
programs (#47): each program has `@memory.ops`, whose stated results a
replay of its ops on bytes gives again, and `@memory.exposed`, each with a
run built to stay defined."""

from std.collections import Dict
from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.types import int_width
from monk_ir.generate import exposure, memops
from monk_ir.generate.program import SAFE_FUEL, program
from monk_ir.generate.rng import Rng
from monk_ir.ir.body import Op
from monk_ir.ir.module import Func
from monk_ir.text.chars import print_symbol
from generated import funcs, top_ops

comptime SEEDS = 200


def memops_func(seed: Int) raises -> Tuple[Func, List[String], List[String]]:
    """`@memory.ops` of the seed's program, the argument of its run with
    stated results, and those results."""
    var rng = Rng(UInt64(seed))
    var p = program(rng)
    var symbol = print_symbol(String(memops.FUNCTION))
    var args = List[String]()
    var expected = List[String]()
    var stated = 0
    var defined = 0
    for r in p.runs:
        if r.func != symbol:
            continue
        assert_equal(r.fuel, SAFE_FUEL)
        if r.expect:
            stated += 1
            args = r.args.copy()
            match r.expect.value():
                case .values(v):
                    expected = v.copy()
                case _:
                    raise Error("@memory.ops must return")
        else:
            assert_true(r.defined)
            defined += 1
    assert_equal(stated, 1, String("seed ", seed))
    assert_equal(defined, 1, String("seed ", seed))
    for f in funcs(p.module):
        if f.name == memops.FUNCTION:
            return (f.copy(), args^, expected^)
    raise Error(String("seed ", seed, ": no @memory.ops"))


def replay(f: Func, x: Int64) raises -> List[String]:
    """The results of `f` on `x`, from its ops run on a list of bytes."""
    var ints = Dict[String, Int64]()
    var ptrs = Dict[String, Int]()
    var bytes = List[UInt8]()
    ints[f.params[0].name] = x
    var out = List[String]()
    for op in top_ops(f):
        var n = op.name
        if n == "alloca":
            ptrs[op.results[0].name] = 0
            for _ in range(memops.SIZE):
                bytes.append(0)
        elif n == "const":
            ints[op.results[0].name] = Int64(
                Int(op.attrs[0].as_integer().value().text)
            )
        elif n == "xor":
            ints[op.results[0].name] = (
                ints[op.operands[0]] ^ ints[op.operands[1]]
            )
        elif n == "ptradd":
            ptrs[op.results[0].name] = ptrs[op.operands[0]] + Int(
                ints[op.operands[1]]
            )
        elif n == "store":
            var v = UInt64(ints[op.operands[0]])
            var at = ptrs[op.operands[1]]
            for i in range(8):
                bytes[at + i] = UInt8((v >> UInt64(8 * i)) & 0xFF)
        elif n == "load":
            var at = ptrs[op.operands[0]]
            var v = UInt64(0)
            for i in range(8):
                v |= UInt64(bytes[at + i]) << UInt64(8 * i)
            ints[op.results[0].name] = Int64(v)
        elif n == "memset":
            var at = ptrs[op.operands[0]]
            var b = UInt8(ints[op.operands[1]] & 0xFF)
            for i in range(Int(ints[op.operands[2]])):
                bytes[at + i] = b
        elif n == "memcpy" or n == "memmove":
            var d = ptrs[op.operands[0]]
            var s = ptrs[op.operands[1]]
            var before = bytes.copy()
            for i in range(Int(ints[op.operands[2]])):
                bytes[d + i] = before[s + i]
        elif n == "ret":
            for v in op.operands:
                out.append(String(ints[v]))
        else:
            raise Error(String("an unexpected op ", n))
    return out^


def test_stated_results_are_those_of_a_replay() raises:
    for seed in range(SEEDS):
        var t = memops_func(seed)
        var x = Int64(Int(t[1][0]))
        assert_equal(replay(t[0], x), t[2], String("seed ", seed))


def test_every_program_moves_both_ways_copies_and_sets() raises:
    var widths = List[UInt32]()
    for seed in range(SEEDS):
        var f = memops_func(seed)[0].copy()
        var ints = Dict[String, Int64]()
        var types = Dict[String, UInt32]()
        var ptrs = Dict[String, Int]()
        var up = 0
        var down = 0
        var copies = 0
        var sets = 0
        for op in top_ops(f):
            if op.name == "const":
                ints[op.results[0].name] = Int64(
                    Int(op.attrs[0].as_integer().value().text)
                )
                types[op.results[0].name] = int_width(op.results[0].ty).value()
            elif op.name == "alloca":
                ptrs[op.results[0].name] = 0
            elif op.name == "ptradd":
                ptrs[op.results[0].name] = ptrs[op.operands[0]] + Int(
                    ints[op.operands[1]]
                )
            elif op.name in ["memcpy", "memmove", "memset"]:
                var w = types[op.operands[2]]
                if w not in widths:
                    widths.append(w)
            if op.name == "memmove":
                var d = ptrs[op.operands[0]]
                var s = ptrs[op.operands[1]]
                var n = Int(ints[op.operands[2]])
                assert_true(
                    abs(d - s) < n, String("seed ", seed, ": no overlap")
                )
                if d > s:
                    up += 1
                else:
                    down += 1
            elif op.name == "memcpy":
                copies += 1
            elif op.name == "memset":
                sets += 1
        assert_equal(up, 1, String("seed ", seed))
        assert_equal(down, 1, String("seed ", seed))
        assert_equal(copies, 1, String("seed ", seed))
        assert_equal(sets, 2, String("seed ", seed))
    assert_equal(len(widths), 4)


def test_every_program_turns_an_exposed_address_back_into_pointers() raises:
    var through_memory = 0
    var widths = List[UInt32]()
    var symbol = print_symbol(String(exposure.FUNCTION))
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var found = False
        for f in funcs(p.module):
            if f.name != exposure.FUNCTION:
                continue
            found = True
            var w = int_width(f.params[0].ty).value()
            if w not in widths:
                widths.append(w)
            var exposes = 0
            var rebuilt = 0
            for op in top_ops(f):
                if op.name == "ptr_expose":
                    exposes += 1
                elif op.name == "ptr_from_int":
                    rebuilt += 1
                    if op.operands[0] == "c":
                        through_memory += 1
            assert_equal(exposes, 1, String("seed ", seed))
            assert_equal(rebuilt, 2, String("seed ", seed))
        assert_true(found, String("seed ", seed, ": no @memory.exposed"))
        var stated = 0
        var defined = 0
        for r in p.runs:
            if r.func != symbol:
                continue
            if r.expect:
                stated += 1
                match r.expect.value():
                    case .values(v):
                        assert_equal(v[0], r.args[0])
                        assert_equal(Int(v[1]), Int(r.args[0]) ^ 1)
                    case _:
                        raise Error("@memory.exposed must return")
            else:
                assert_true(r.defined)
                defined += 1
        assert_equal(stated, 1, String("seed ", seed))
        assert_equal(defined, 1, String("seed ", seed))
    assert_equal(len(widths), 4)
    assert_true(through_memory > SEEDS // 4)
    assert_true(through_memory < 3 * SEEDS // 4)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
