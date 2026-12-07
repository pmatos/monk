"""The effect summaries of functions (ADR-2026-11-09-1541), on the shared
cases of `tests/dialects/effect-summaries.cases`, which
`lean/KoanTest/SummaryCases.lean` reads too, so each summary here is
`SymbolTable.summary`. Each case gives the summary of every function of
every symbol table of its module, by the path of symbols that leads to it.
The port of funk's `crates/funk-ir/tests/summaries.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.effects import Effects
from monk_ir.ir.module import OWN, Func, Item, Module, NestedModule, item_name
from monk_ir.summary import Summaries
from monk_ir.text.parse import parse
from monk_ir.verify.module import verify

comptime CASES = "tests/dialects/effect-summaries.cases"
"""The shared cases."""


@fieldwise_init
struct Sum(Copyable, Movable):
    """The summary that a case gives a function, by its path."""

    var path: List[String]
    var set: String


@fieldwise_init
struct Case(Copyable, Movable):
    """One shared case: its name, its summaries and its text."""

    var name: String
    var sums: List[Sum]
    var text: String


def cases() raises -> List[Case]:
    """The shared cases, in order."""
    var all: String
    with open(CASES, "r") as f:
        all = f.read()
    var out = List[Case]()
    var pieces = all.split("=== ")
    for k in range(1, len(pieces)):
        var lines = pieces[k].split("\n")
        # Rust's `lines` gives no line after a final line feed.
        if len(lines) > 0 and lines[len(lines) - 1] == "":
            _ = lines.pop()
        assert_true(len(lines) > 0, "a case has a name")
        var name = String(lines[0])
        var sums = List[Sum]()
        var text = String()
        for i in range(1, len(lines)):
            var line = lines[i]
            if text == "" and line.startswith("@"):
                var words = line.split(" ")
                var set = String(words.pop())
                var path = List[String]()
                for w in words:
                    assert_true(w.startswith("@"), "a path is of symbols")
                    path.append(String(w[byte=1:]))
                sums.append(Sum(path^, set^))
            else:
                text += String(line, "\n")
        out.append(Case(name^, sums^, text^))
    return out^


def table(m: Module, path: List[String]) raises -> Int:
    """The symbol table that `path` leads to, through nested modules."""
    var t = OWN
    for name in path:
        var found = False
        for i in m.items_of(t):
            match i:
                case .module(n):
                    if m.nested[n].name == name:
                        t = n
                        found = True
                        break
                case _:
                    pass
        assert_true(found, String("no module @", name))
    return t


def func_paths(
    m: Module, pre: List[String], t: Int, mut out: List[List[String]]
):
    """The path of every function of every table under the table `t`,
    behind `pre`."""
    for i in m.items_of(t):
        var path = pre.copy()
        path.append(item_name(i, m.nested))
        match i:
            case .func(_):
                out.append(path^)
            case .module(n):
                func_paths(m, path, n, out)
            case _:
                pass


def find_func(m: Module, name: String) raises -> Func:
    """The function `name` among the module's own items."""
    for i in m.items:
        match i:
            case .func(f):
                if f.name == name:
                    return f.copy()
            case _:
                pass
    raise Error(String("@", name))


def first_func(m: Module) raises -> Func:
    """The first function among the module's own items."""
    for i in m.items:
        match i:
            case .func(f):
                return f.copy()
            case _:
                pass
    raise Error("@f")


def show(paths: List[List[String]]) -> String:
    """The paths, one per line."""
    var out = String()
    for p in paths:
        out += String("/".join(p), "\n")
    return out^


def test_each_summary_is_the_one_lean_gives() raises:
    var reg = core_registry()
    var cs = cases()
    assert_equal(len(cs), 15)
    for c in cs:
        var m: Module
        try:
            m = parse(c.text, reg)
        except e:
            raise Error(String(c.name, ": ", e))
        if c.name != "unknown-callee":
            var ds = verify(m, reg)
            var shown = String()
            for d in ds:
                shown += String(d, "\n")
            assert_equal(len(ds), 0, String(c.name, ": ", shown))
        var paths = List[List[String]]()
        func_paths(m, List[String](), OWN, paths)
        var named = List[List[String]]()
        for s in c.sums:
            named.append(s.path.copy())
        assert_equal(
            show(named),
            show(paths),
            String(c.name, ": the case names every function"),
        )
        for s in c.sums:
            var outer = s.path.copy()
            var func = outer.pop()
            var sums = Summaries(m.items_of(table(m, outer)), reg)
            var sum = sums.summary(func)
            assert_true(Bool(sum), String(c.name, ": @", func))
            assert_equal(
                String(sum.value()),
                s.set,
                String(c.name, ": ", "/".join(s.path)),
            )


def test_a_call_in_place_carries_its_callees_summary() raises:
    """A call in place has its own effects and its callee's summary; a call
    of no function has every effect but control."""
    var reg = core_registry()
    var chain: Optional[Case] = None
    var lost: Optional[Case] = None
    for c in cases():
        if c.name == "chain-of-three":
            chain = c.copy()
        if c.name == "unknown-callee":
            lost = c.copy()
    assert_true(Bool(chain), "the case exists")
    var m = parse(chain.value().text, reg)
    var s = Summaries(m.items, reg)
    var f = find_func(m, "h")
    ref ops = f.body.blocks[0].ops
    var in_h = s.in_func(f)
    assert_equal(String(in_h.op_effects(s, reg, ops[0])), "may-ub")
    assert_equal(String(in_h.op_effects(s, reg, ops[1])), "may-poison")
    assert_equal(String(in_h.op_effects(s, reg, ops[2])), "control")
    assert_true(not s.summary("nowhere"))
    assert_true(Bool(lost), "the case exists")
    var m2 = parse(lost.value().text, reg)
    var g = first_func(m2)
    var s2 = Summaries(m2.items, reg)
    var e = s2.in_func(g).op_effects(s2, reg, g.body.blocks[0].ops[0])
    assert_true(e == Effects.all().caller_view(), String(e))
    assert_true(e.reads.every)


def test_a_long_chain_of_calls_has_its_last_callees_effects() raises:
    """A chain of calls as long as a deep recursion would overflow takes no
    stack per call."""
    var reg = core_registry()
    var n = 20_000
    var text = String()
    for i in range(n):
        text += String(
            "func @f",
            i,
            "(%a: i8) -> i8 {\n^entry:\n  %r: i8 = call @f",
            i + 1,
            " %a @0\n  ret %r @0\n}\n\n",
        )
    text += String(
        "func @f",
        n,
        "(%a: i8) -> i8 {\n^entry:\n  %r: i8 = sdiv %a, %a @0\n  ret %r @0",
        "\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )
    var m: Module
    try:
        m = parse(text, reg)
    except e:
        raise Error(String("the chain parses: ", e))
    var s = Summaries(m.items, reg)
    var first = s.summary("f0")
    assert_true(Bool(first) and String(first.value()) == "may-ub")
    var mid = s.summary(String("f", n // 2))
    assert_true(Bool(mid) and String(mid.value()) == "may-ub")


def test_a_tail_call_in_place_keeps_its_own_control() raises:
    """A tail call in place has its own control and its callee's summary;
    one that picks its callee has every effect, control included
    (`SymbolTable.opEffects`)."""
    var reg = core_registry()
    var m: Optional[Module] = None
    for c in cases():
        if c.name == "indirect-tail-call":
            m = parse(c.text, reg)
    assert_true(Bool(m), "the case exists")
    var s = Summaries(m.value().items, reg)
    var dispatch = find_func(m.value(), "dispatch")
    var picked = s.in_func(dispatch).op_effects(
        s, reg, dispatch.body.blocks[0].ops[0]
    )
    assert_true(picked == Effects.all(), String(picked))
    var forward = find_func(m.value(), "forward")
    var direct = s.in_func(forward).op_effects(
        s, reg, forward.body.blocks[0].ops[0]
    )
    assert_true(direct == Effects.all(), String(direct))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
