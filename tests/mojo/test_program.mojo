"""Checks of the programs that the differential harness runs (pmatos/funk#165): the
port of funk's `crates/funk-ir/tests/program.rs`."""

from std.collections import Dict
from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.dialects.in_tree import in_tree
from monk_ir.dialects.core.float_text import read_float, spell_float
from monk_ir.dialects.core.types import float_format, int_width, ptr_type
from monk_ir.generate.bounded import SAFE_PREFIX
from monk_ir.generate.draw import backend_widths
from monk_ir.generate.floats import FLOAT_PREFIX
from monk_ir.generate import exposure, global_fields, memops
from monk_ir.generate.memory import MEMORY_FUNCTION
from monk_ir.generate.program import (
    SAFE_FUEL,
    Expect,
    Program,
    Run,
    program,
    sidecar_of,
)
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import SYM, Attr, Type
from monk_ir.ir.int import Integer
from monk_ir.ir.module import Func
from monk_ir.text.chars import print_symbol
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from generated import funcs, top_ops

comptime SEEDS = 400


def programs() -> List[Program]:
    """The programs of the seeds from 0."""
    var out = List[Program]()
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        out.append(program(rng))
    return out^


def test_programs_are_valid_and_deterministic() raises:
    var reg = in_tree()
    var ps = programs()
    for seed in range(SEEDS):
        ref p = ps[seed]
        assert_equal(len(verify(p.module, reg)), 0, String("seed ", seed))
        var rng = Rng(UInt64(seed))
        var again = program(rng)
        assert_equal(
            print_module(p.module),
            print_module(again.module),
            String("seed ", seed),
        )
        assert_equal(p.sidecar(), again.sidecar(), String("seed ", seed))


def lowered(t: Type, func: String) -> Bool:
    """Whether the backend lowers `t`, a type of the function `func`: an
    integer of one of its widths, a float in a float function, or a stack
    address in a memory function."""
    var w = int_width(t)
    if w:
        return w.value() in backend_widths()
    var f = float_format(t)
    if f:
        var e = f.value()[0]
        var m = f.value()[1]
        return func.startswith(FLOAT_PREFIX) and (
            (e == 8 and m == 23) or (e == 11 and m == 52)
        )
    return (
        func == MEMORY_FUNCTION
        or func == memops.FUNCTION
        or func == exposure.FUNCTION
        or func == global_fields.FUNCTION
    ) and t == ptr_type(0)


def stated_memory(r: Run) -> Bool:
    """Whether `r` runs a memory function that has a run whose results
    the generator states and one built to stay defined."""
    return (
        r.func == print_symbol(String(memops.FUNCTION))
        or r.func == print_symbol(String(exposure.FUNCTION))
        or r.func == print_symbol(String(global_fields.FUNCTION))
    )


def test_global_field_runs_check_initialized_and_written_values() raises:
    for seed in range(32):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var explicit = 0
        var native = 0
        for r in p.runs:
            if r.func == print_symbol(String(global_fields.FUNCTION)):
                if r.expect:
                    explicit += 1
                    match r.expect.value():
                        case .values(v):
                            assert_equal(len(v), 2)
                            assert_true(v[0] != v[1])
                            assert_equal(v[1], r.args[0])
                        case _:
                            raise Error("a global field must return normally")
                elif r.defined:
                    native += 1
        assert_equal(explicit, 1)
        assert_equal(native, 1)


def test_every_program_exercises_integer_and_pointer_stack_slots() raises:
    var widths = List[Type]()
    for seed in range(32):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var found = False
        for f in funcs(p.module):
            if f.name != MEMORY_FUNCTION:
                continue
            found = True
            ref integer = f.params[0].ty
            if integer not in widths:
                widths.append(integer.copy())
            var types = Dict[String, Type]()
            types[f.params[0].name] = integer.copy()
            var allocated = List[String]()
            var loaded = List[Type]()
            var stored = List[Type]()
            var indexed = False
            for op in top_ops(f):
                if op.name == "alloca":
                    allocated.append(op.attrs[1].text())
                elif op.name == "load":
                    loaded.append(op.results[0].ty.copy())
                elif op.name == "store":
                    stored.append(types[op.operands[0]].copy())
                elif op.name == "ptradd":
                    indexed = True
                for d in op.results:
                    types[d.name] = d.ty.copy()
            for element in [integer.copy(), ptr_type(0)]:
                assert_true(element.name in allocated)
                assert_true(element in stored)
                assert_true(element in loaded)
            assert_true(indexed)
        assert_true(found, String("seed ", seed, " has no memory function"))
    assert_true(len(widths) > 1)


def test_programs_take_only_the_types_that_the_backend_lowers() raises:
    var ps = programs()
    for seed in range(SEEDS):
        for f in funcs(ps[seed].module):
            for d in f.params:
                assert_true(
                    lowered(d.ty, f.name), String("seed ", seed, ": ", d.ty)
                )
            for t in f.results:
                assert_true(lowered(t, f.name), String("seed ", seed, ": ", t))
            for o in top_ops(f):
                for d in o.results:
                    assert_true(
                        lowered(d.ty, f.name), String("seed ", seed, ": ", d.ty)
                    )


def find(fs: List[Func], symbol: String) -> Optional[Int]:
    """The index of the function of `fs` whose symbol text writes as
    `symbol`."""
    for i in range(len(fs)):
        if print_symbol(fs[i].name) == symbol:
            return i
    return None


def test_every_function_runs_on_arguments_of_its_types() raises:
    var ps = programs()
    for seed in range(SEEDS):
        ref p = ps[seed]
        var fs = funcs(p.module)
        var ran = List[String]()
        for r in p.runs:
            if r.work_item:
                assert_equal(r.func, "@device::@coordinates")
                assert_equal(len(r.args), 0)
                assert_true(Bool(r.expect))
                continue
            var at = find(fs, r.func)
            assert_true(
                Bool(at), String("seed ", seed, ": no function ", r.func)
            )
            ref f = fs[at.value()]
            assert_equal(
                len(r.args), len(f.params), String("seed ", seed, ": ", r.func)
            )
            for i in range(len(r.args)):
                ref a = r.args[i]
                ref d = f.params[i]
                var fmt = float_format(d.ty)
                if fmt:
                    var e = fmt.value()[0]
                    var m = fmt.value()[1]
                    var bits = read_float(e, m, a)
                    assert_true(Bool(bits), String("seed ", seed, ": ", a))
                    assert_equal(
                        spell_float(e, m, bits.value()),
                        a,
                        String("seed ", seed, ": ", a),
                    )
                    continue
                var w = int_width(d.ty).value()
                if w == 1:
                    assert_true(
                        a == "true" or a == "false",
                        String("seed ", seed, ": ", a),
                    )
                else:
                    var v = Integer.parse(a)
                    assert_true(Bool(v), String("seed ", seed, ": ", a))
                    assert_true(
                        v.value().fits_signed(w),
                        String("seed ", seed, ": ", a, " at i", w),
                    )
            if r.func not in ran:
                ran.append(r.func)
        for f in fs:
            var s = print_symbol(f.name)
            assert_true(s in ran, String("seed ", seed, ": ", s, " never runs"))


def test_each_seed_runs_a_nested_kernel_at_a_valid_work_item() raises:
    for seed in range(32):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var kernels = 0
        for r in p.runs:
            if not r.work_item:
                continue
            kernels += 1
            ref w = r.work_item.value()
            for d in range(3):
                assert_true(w.id[d] < w.group_size[d])
                assert_true(w.group_id[d] < w.num_groups[d])
            var sidecar = p.sidecar()
            assert_true(String("work_item = ", w.toml()) in sidecar, sidecar)
        assert_equal(kernels, 1)
        var found = False
        for device in p.module.nested:
            if device.name != "device":
                continue
            for item in device.items:
                match item:
                    case .func(f):
                        if f.name == "coordinates":
                            found = True
                            assert_equal(len(f.params), 0)
                            assert_equal(len(f.results), 4)
                    case _:
                        pass
        assert_true(found)


def test_no_run_is_made_twice() raises:
    var ps = programs()
    for seed in range(SEEDS):
        var seen = List[String]()
        for r in ps[seed].runs:
            var key = String(r.func, "\x00", String("\x00").join(r.args))
            assert_false(
                key in seen,
                String("seed ", seed, ": ", r.func, " runs twice"),
            )
            seen.append(key)


def test_some_runs_are_planted_to_end_in_ub_and_some_to_run_out_of_fuel() raises:
    var ub = 0
    var fuel = 0
    for p in programs():
        for r in p.runs:
            if r.expect == Optional(Expect.ub()):
                ub += 1
            if r.expect == Optional(Expect.fuel_exhausted()):
                fuel += 1
    assert_true(ub >= SEEDS // 4, String(ub, " planted UB runs"))
    assert_true(fuel >= SEEDS // 4, String(fuel, " planted fuel runs"))


def calls_itself(o: Attr, caller: String) -> Bool:
    """Whether `o` is the symbol `caller`."""
    return o.kind() == SYM and o.text() == caller


def test_programs_have_what_the_harness_must_run() raises:
    var freezes = 0
    var poisons = 0
    var calls = 0
    var recursion = 0
    var branches = 0
    for p in programs():
        for f in funcs(p.module):
            for o in top_ops(f):
                if o.name == "freeze":
                    freezes += 1
                elif o.name == "poison":
                    poisons += 1
                elif o.name == "cond_br":
                    branches += 1
                elif o.name == "call":
                    calls += 1
                    for a in o.attrs:
                        if calls_itself(a, f.name):
                            recursion += 1
                            break
    var whats: List[String] = [
        "freeze",
        "poison",
        "call",
        "recursive call",
        "cond_br",
    ]
    var ns: List[Int] = [freezes, poisons, calls, recursion, branches]
    for i in range(len(whats)):
        assert_true(ns[i] >= 50, String(ns[i], " of ", whats[i]))


def test_programs_hold_functions_that_iterate_and_end() raises:
    var loops = 0
    var selves = 0
    var pairs = 0
    var ps = programs()
    for seed in range(SEEDS):
        var bounded = False
        for f in funcs(ps[seed].module):
            ref n = f.name
            if n.startswith("bounded.") or n.startswith(SAFE_PREFIX):
                bounded = True
            if ".loop" in n:
                loops += 1
            if ".self" in n:
                selves += 1
            if ".even" in n:
                pairs += 1
        assert_true(bounded, String("seed ", seed, ": no bounded function"))
    var whats: List[String] = ["loop", "recursion", "mutual recursion"]
    var ns: List[Int] = [loops, selves, pairs]
    for i in range(len(whats)):
        assert_true(ns[i] >= 50, String(ns[i], " of ", whats[i]))


def test_every_program_has_a_function_built_to_stay_defined() raises:
    var ps = programs()
    for seed in range(SEEDS):
        ref p = ps[seed]
        var any = False
        for f in funcs(p.module):
            if f.name.startswith(SAFE_PREFIX):
                any = True
        assert_true(
            any, String("seed ", seed, ": no function built to stay defined")
        )
        for r in p.runs:
            var safe = r.func.startswith(
                String("@", SAFE_PREFIX)
            ) or r.func.startswith(String('@"', SAFE_PREFIX))
            safe = safe or r.func == print_symbol(String(MEMORY_FUNCTION))
            if stated_memory(r):
                safe = not Bool(r.expect)
            assert_equal(r.defined, safe, String("seed ", seed, ": ", r.func))
            if safe:
                assert_equal(
                    r.fuel, SAFE_FUEL, String("seed ", seed, ": ", r.func)
                )
                assert_false(
                    Bool(r.expect), String("seed ", seed, ": ", r.func)
                )


def test_a_function_built_to_stay_defined_holds_only_ops_that_stay_defined() raises:
    """A function built to stay defined has no op that makes poison or UB
    on defined operands: no `poison`, no flag, and each shift amount and
    divisor comes from a mask. It calls only functions like itself."""
    var shifts = 0
    var divisions = 0
    var ps = programs()
    for seed in range(SEEDS):
        for f in funcs(ps[seed].module):
            if not f.name.startswith(SAFE_PREFIX):
                continue
            for o in top_ops(f):
                assert_true(
                    o.name != "poison", String("seed ", seed, ": ", f.name)
                )
                for a in o.attrs:
                    var flag = (
                        a.is_word("nuw")
                        or a.is_word("nsw")
                        or a.is_word("exact")
                    )
                    assert_false(
                        flag, String("seed ", seed, ": ", f.name, ": ", o.name)
                    )
                    if o.name == "call" and a.kind() == SYM:
                        assert_true(
                            a.text().startswith(SAFE_PREFIX),
                            String(
                                "seed ", seed, ": ", f.name, " calls ", a.text()
                            ),
                        )
                if o.name == "shl" or o.name == "lshr" or o.name == "ashr":
                    shifts += 1
                elif (
                    o.name == "sdiv"
                    or o.name == "udiv"
                    or o.name == "srem"
                    or o.name == "urem"
                ):
                    divisions += 1
    assert_true(shifts >= 50, String(shifts, " shifts"))
    assert_true(divisions >= 50, String(divisions, " divisions"))


def is_division(name: String) -> Bool:
    """Whether `name` names a division or a remainder."""
    return "div" in name or "rem" in name


def test_every_kind_of_ub_is_planted_beside_a_near_miss() raises:
    """Every kind of UB is planted, each beside a near miss with a known
    result."""
    var by_zero = 0
    var by_poison = 0
    var min_by_minus_one = 0
    var poison_by_minus_one = 0
    var branch = 0
    var trap = 0
    var near_misses = 0
    var poison_results = 0
    for p in programs():
        for f in funcs(p.module):
            if not f.name.startswith("planted.ub"):
                continue
            var names = List[String]()
            for o in f.body.blocks[0].ops:
                names.append(o.name)
            _ = names.pop()
            var unreachable = False
            for o in top_ops(f):
                if o.name == "unreachable":
                    unreachable = True
            if unreachable:
                assert_true(
                    names == ["const"],
                    "a planted unreachable of an unknown shape",
                )
                trap += 1
                continue
            if names == ["poison"]:
                branch += 1
            elif (
                len(names) == 2
                and names[0] == "const"
                and is_division(names[1])
            ):
                by_zero += 1
            elif (
                len(names) == 2
                and names[0] == "poison"
                and is_division(names[1])
            ):
                by_poison += 1
            elif (
                len(names) == 3 and names[0] == "const" and names[1] == "const"
            ):
                min_by_minus_one += 1
            elif (
                len(names) == 3 and names[0] == "poison" and names[1] == "const"
            ):
                poison_by_minus_one += 1
            else:
                raise Error(
                    String(
                        "a planted UB of an unknown shape: ", ", ".join(names)
                    )
                )
        for r in p.runs:
            if r.expect and not r.work_item and not stated_memory(r):
                match r.expect.value():
                    case .values(v):
                        near_misses += 1
                        if "poison" in v:
                            poison_results += 1
                    case _:
                        pass
    var whats: List[String] = [
        "division by zero",
        "division by poison",
        "signed minimum by -1",
        "poison by -1",
        "branch on poison",
        "unreachable reached",
        "near misses",
        "near misses that give poison",
    ]
    var ns: List[Int] = [
        by_zero,
        by_poison,
        min_by_minus_one,
        poison_by_minus_one,
        branch,
        trap,
        near_misses,
        poison_results,
    ]
    for i in range(len(whats)):
        assert_true(ns[i] >= 10, String(ns[i], " of ", whats[i]))


def test_the_sidecar_writes_a_defined_run_and_a_near_miss() raises:
    var runs: List[Run] = [
        Run("@f", List[String](), 7, None, True),
        Run("@g", List[String](), 7, Expect.values(["-5", "poison"]), False),
    ]
    assert_equal(
        sidecar_of(runs),
        (
            'tests = [\n  { func = "@f", args = [], fuel = 7, defined = true'
            ' },\n  { func = "@g", args = [], fuel = 7, expect = ["-5",'
            ' "poison"] },\n]\n'
        ),
    )


def test_the_sidecar_spells_a_quoted_symbol_with_escapes() raises:
    var runs: List[Run] = [Run('@"a\\"b\n"', ["-1"], 7, Expect.ub(), False)]
    assert_equal(
        sidecar_of(runs),
        (
            'tests = [\n  { func = "@\\"a\\\\\\"b\\u000a\\"", args = ["-1"],'
            ' fuel = 7, expect = "ub" },\n]\n'
        ),
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
