"""Checks of the generated module that calls the world (#47): each seed's
`@world.exchange` is valid and calls `@world.reply` once, directly or
through its address, taken with `funcaddr` or loaded from `@world.table`,
and the stated results of each run are those that
a reading of its script, of the callback's constant and of which accesses
are volatile gives."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.in_tree import in_tree
from monk_ir.generate.program import Run, sidecar_of
from monk_ir.generate.rng import Rng
from monk_ir.generate.world import (
    CALLBACK,
    FOREIGN,
    FUNCTION,
    TABLE,
    world_program,
)
from monk_ir.ir.body import Op
from monk_ir.ir.globals import Global
from monk_ir.ir.module import Module
from monk_ir.text.chars import print_symbol
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from generated import funcs, top_ops

comptime SEEDS = 200


def wrap_i8(v: Int) -> Int:
    """`v` wrapped to `i8` and read as signed."""
    var b = v & 255
    return b - 256 if b > 127 else b


def stored(line: StringSpan) raises -> Int:
    """The byte that the `store 0 0 0xNN` action `line` writes."""
    assert_true(line.startswith("store 0 0 0x"))
    return atol(line[byte=12:], 16)


@fieldwise_init
struct Volatiles(Copyable, Movable):
    """Which of a world module's accesses are volatile."""

    var store: Bool
    """The store of the argument."""
    var load: Bool
    """The load before the plain one, whose value the function returns."""
    var bump: Bool
    """The store of `@world.bump`."""


def is_volatile(o: Op) -> Bool:
    """Whether `o` is a volatile load or store."""
    for a in o.attrs:
        if a.is_word("volatile"):
            return True
    return False


def volatiles(m: Module) raises -> Volatiles:
    """Which of `m`'s accesses are volatile, read from its ops. A volatile
    load comes before the plain one, and the function returns its value
    third."""
    var v = Volatiles(False, False, False)
    for f in funcs(m):
        var seen = String("")
        var seen_at = -1
        var plain_at = -1
        var at = 0
        for o in top_ops(f):
            at += 1
            if f.name == CALLBACK:
                if is_volatile(o):
                    assert_equal(o.name, "store")
                    v.bump = True
                continue
            if o.name == "load" and is_volatile(o):
                v.load = True
                seen = o.results[0].name
                seen_at = at
            elif o.name == "load" and o.results[0].name == "changed":
                plain_at = at
            elif o.name == "store" and is_volatile(o):
                v.store = True
            elif o.name == "ret":
                var n = 3 if v.load else 2
                if len(o.operands) == n + 1:
                    assert_equal(o.operands[n], "moved")
                else:
                    assert_equal(len(o.operands), n)
                assert_equal(len(f.results), len(o.operands))
                if v.load:
                    assert_true(seen_at < plain_at)
                    assert_equal(o.operands[2], seen)
    return v^


def scripted(
    script: String, input: Int, bump: Int, v: Volatiles
) raises -> List[String]:
    """The values that a run on `input` at `script` returns: the reply,
    then the byte that the store action writes or, when the world calls
    `@world.bump` back, the byte it finds plus the callback's constant,
    then the answer to the volatile load when there is one. A callback
    script is what a module that exports `@world.bump` takes, and only
    that, and each volatile access takes an answer at its place."""
    var lines = script.split("\n")
    assert_equal(lines[len(lines) - 1], "")
    var at = 0
    if v.store:
        assert_equal(lines[at], "answer")
        at += 1
    var answer: String
    var changed: Int
    if lines[at].startswith("callback "):
        assert_true(bump != 0)
        assert_equal(
            lines[at],
            String("callback ", print_symbol(String(CALLBACK)), " ptr(0, 0)"),
        )
        at += 1
        var before = input
        if lines[at].startswith("store "):
            before = stored(lines[at])
            at += 1
        if v.bump:
            assert_equal(lines[at], "answer")
            at += 1
        answer = String(lines[at])
        changed = wrap_i8(before + bump)
        at += 1
    else:
        assert_equal(bump, 0)
        assert_true(not v.bump)
        answer = String(lines[at])
        changed = stored(lines[at + 1])
        at += 2
    assert_true(answer.startswith("answer "))
    var values: List[String] = [String(answer[byte=7:]), String(changed)]
    if v.load:
        assert_true(lines[at].startswith("answer "))
        var seen = atol(lines[at][byte=7:])
        assert_true(seen >= -128 and seen <= 127 and seen != changed)
        values.append(String(seen))
        at += 1
    assert_equal(at, len(lines) - 1)
    return values^


def test_world_modules_are_valid_and_deterministic() raises:
    var reg = in_tree()
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = world_program(rng)
        assert_equal(len(verify(p.module, reg)), 0, String("seed ", seed))
        var again_rng = Rng(UInt64(seed))
        var again = world_program(again_rng)
        assert_equal(print_module(p.module), print_module(again.module))
        assert_equal(p.sidecar(), again.sidecar())


def declaration_text(m: Module) -> String:
    """The line of `m`'s text that declares `@world.reply`."""
    for line in print_module(m).split("\n"):
        if (
            line.startswith("extern ")
            and String(print_symbol(String(FOREIGN)), "(") in line
        ):
            return String(line)
    return ""


def table_global(m: Module) -> Optional[Global]:
    """`m`'s global `@world.table`, when it has one."""
    for item in m.items:
        match item:
            case .global_(g):
                if g.name == TABLE:
                    return g.copy()
            case _:
                pass
    return None


def table_of(m: Module, seed: Int) raises -> Optional[UInt64]:
    """How far past `@world.reply`'s start the moved address of
    `@world.table` points, when `m` has the table. The table holds the
    declaration's address and the moved one, in either order."""
    guard case .Some(g) = table_global(m) else:
        return None
    assert_equal(g.memory, 0, String("seed ", seed))
    assert_equal(g.size, 16, String("seed ", seed))
    assert_equal(g.align, 8)
    assert_equal(len(g.init), 2)
    var offsets = List[UInt64]()
    for piece in g.init:
        match piece:
            case .addr(a):
                assert_equal(a.sym, FOREIGN)
                offsets.append(a.offset)
            case _:
                raise Error(String("seed ", seed, ": a table piece not addr"))
    assert_true(offsets[0] == 0 or offsets[1] == 0, String("seed ", seed))
    var moved = offsets[0] + offsets[1]
    assert_true(moved >= 1 and moved <= 64, String("seed ", seed))
    return moved


def test_each_run_states_what_its_script_gives() raises:
    var tables = 0
    var constant_tables = 0
    var swapped_tables = 0
    var variadic = 0
    var nocallback = 0
    var markers = 0
    var indirect = 0
    var callbacks = 0
    var primed = 0
    var wrapped = 0
    var volatile_stores = 0
    var volatile_loads = 0
    var volatile_bumps = 0
    var volatile_stores_read = 0
    var widths = List[String]()
    for seed in range(SEEDS):
        var rng = Rng(UInt64(seed))
        var p = world_program(rng)
        var head = declaration_text(p.module)
        assert_true(head != "", String("seed ", seed))
        if "..." in head:
            variadic += 1
        if "nocallback" in head:
            nocallback += 1
        if "sext" in head or "zext" in head:
            markers += 1
        var calls = 0
        var bump = 0
        var table = table_of(p.module, seed)
        if table:
            tables += 1
            var g = table_global(p.module).value().copy()
            constant_tables += Int(g.constant)
            match g.init[0]:
                case .addr(a):
                    swapped_tables += Int(a.offset != 0)
                case _:
                    pass
        var vol = volatiles(p.module)
        volatile_stores += Int(vol.store)
        volatile_loads += Int(vol.load)
        volatile_bumps += Int(vol.bump)
        for f in funcs(p.module):
            if f.name == CALLBACK:
                callbacks += 1
                assert_true("nocallback" not in head, String("seed ", seed))
                for o in top_ops(f):
                    if o.name == "const":
                        bump = atol(o.attrs[0].text())
                continue
            assert_equal(f.name, FUNCTION)
            var w = f.results[0].name
            if w not in widths:
                widths.append(w)
            var address = String("")
            var tabled = 0
            for o in top_ops(f):
                if o.name == "call_indirect":
                    assert_true(address != "", String("seed ", seed))
                if o.name == "funcaddr":
                    assert_true(not table, String("seed ", seed))
                    assert_equal(o.attrs[0].text(), FOREIGN)
                    address = o.results[0].name
                if o.name == "globaladdr":
                    assert_true(Bool(table), String("seed ", seed))
                    assert_equal(o.attrs[0].text(), TABLE)
                    tabled += 1
                if o.name == "load" and o.results[0].name == "f":
                    address = o.results[0].name
                if o.name == "const" and o.results[0].name.endswith(".at"):
                    # The slot that each load reads holds the address it
                    # names: the plain one for the call, the moved one for
                    # the result.
                    var g = table_global(p.module).value().copy()
                    var at = atol(o.attrs[0].text())
                    assert_true(at == 0 or at == 8, String("seed ", seed))
                    var want = UInt64(0)
                    if o.results[0].name == "moved.at":
                        want = table.value()
                    else:
                        assert_equal(o.results[0].name, "f.at")
                    match g.init[at // 8]:
                        case .addr(a):
                            assert_equal(a.offset, want, String("seed ", seed))
                        case _:
                            raise Error(String("seed ", seed))
                if o.name == "call":
                    assert_equal(o.attrs[0].text(), FOREIGN)
                    calls += 1
                if o.name == "call_indirect":
                    assert_equal(o.operands[0], address, String("seed ", seed))
                    var params = o.attrs[0].app_args("params").value().copy()
                    var spelled: List[String] = ["ptr", "i8"]
                    if "..." in head:
                        spelled.append("i8")
                    assert_equal(
                        len(params), len(spelled), String("seed ", seed)
                    )
                    for i in range(len(spelled)):
                        assert_equal(params[i].text(), spelled[i])
                    var results = o.attrs[1].app_args("results").value().copy()
                    assert_equal(len(results), 1)
                    assert_equal(results[0].text(), w)
                    indirect += 1
                    calls += 1
            assert_equal(tabled, 2 if table else 0, String("seed ", seed))
        assert_equal(calls, 1, String("seed ", seed))
        # The declaration's id follows the globals of memory 0 and the
        # definitions, counted from the module.
        var id = len(funcs(p.module))
        for item in p.module.items:
            match item:
                case .global_(g):
                    id += Int(g.memory == 0)
                case _:
                    pass
        assert_equal(len(p.runs), 2)
        assert_true(p.runs[0].args != p.runs[1].args)
        for r in p.runs:
            assert_equal(r.func, print_symbol(String(FUNCTION)))
            assert_true(not r.defined)
            match r.expect.value():
                case .values(stated):
                    var v = stated.copy()
                    if table:
                        assert_equal(
                            v.pop(),
                            String("ptr(", id, ", ", table.value(), ")"),
                            String("seed ", seed),
                        )
                    assert_true(
                        v == scripted(r.world, atol(r.args[0]), bump, vol),
                        String("seed ", seed),
                    )
                    if "callback " in r.world:
                        if "store " in r.world:
                            primed += 1
                        elif vol.store:
                            volatile_stores_read += 1
                        if v[1].startswith("-"):
                            wrapped += 1
                case _:
                    raise Error("a world run must return")
    for n in [
        variadic,
        nocallback,
        markers,
        indirect,
        callbacks,
        volatile_stores,
        volatile_loads,
    ]:
        assert_true(n >= SEEDS // 8 and n <= SEEDS - SEEDS // 8, String(n))
    assert_true(tables >= SEEDS // 8 and tables < indirect, String(tables))
    for n in [constant_tables, swapped_tables]:
        assert_true(n >= SEEDS // 32 and n < tables, String(n))
    assert_equal(len(widths), 4)
    assert_true(primed >= SEEDS // 16, String(primed))
    assert_true(wrapped >= SEEDS // 16, String(wrapped))
    assert_true(
        volatile_bumps >= SEEDS // 16 and volatile_bumps < callbacks,
        String(volatile_bumps),
    )
    assert_true(
        volatile_stores_read >= SEEDS // 16, String(volatile_stores_read)
    )


def test_the_sidecar_spells_a_world_script() raises:
    var runs: List[Run] = [
        Run("@f", ["1"], 7, None, False, None, "answer 2\nanswer\n"),
    ]
    assert_equal(
        sidecar_of(runs),
        (
            'tests = [\n  { func = "@f", args = ["1"], fuel = 7, world ='
            ' "answer 2\\u000aanswer\\u000a" },\n]\n'
        ),
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
