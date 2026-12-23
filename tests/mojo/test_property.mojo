"""Property tests over random modules and random texts: the port of funk's
`crates/funk-ir/tests/property.rs`.

`parse(print(m)) == m` on valid modules from the generator, layout that is
not canonical parses to the same module, and the parser never panics:
whatever text it accepts round-trips, and whatever it rejects, it rejects
with an error.
"""

from std.collections import Dict
from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.fuzz import parse_round_trips
from monk_ir.dialects.core.arith import wrap_flag_sets
from monk_ir.dialects.core.bitwise import bitwise_ops, shift_ops
from monk_ir.dialects.core.compare import predicates
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.div import division_ops
from monk_ir.dialects.core.types import int_width
from monk_ir.dialects.core.width import width_changes
from monk_ir.generate.draw import ROUND_TRIP_MODULES, pick
from monk_ir.generate.rng import Rng
from monk_ir.generate.soup import random_bytes, token_soup
from monk_ir.generate.valid import module
from monk_ir.ir.attr import INT, WORD
from monk_ir.ir.body import Op
from monk_ir.ir.location import Location
from monk_ir.ir.module import Module
from monk_ir.ir.names import is_word
from monk_ir.registry.registry import Registry
from monk_ir.text.chars import quote
from monk_ir.text.parse import parse, parse_bytes
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from generated import funcs, top_ops


def generated() -> List[Module]:
    """The modules of the seeds from 0."""
    var out = List[Module]()
    for seed in range(Int(ROUND_TRIP_MODULES)):
        var rng = Rng(UInt64(seed))
        out.append(module(rng))
    return out^


def test_generated_modules_are_valid_and_round_trip() raises:
    var reg = core_registry()
    var ms = generated()
    for seed in range(len(ms)):
        ref m = ms[seed]
        assert_equal(len(verify(m, reg)), 0, String("seed ", seed))
        var text = print_module(m)
        var back = parse(text, reg)
        assert_true(back == m, String("seed ", seed))
        assert_equal(print_module(back), text, String("seed ", seed))


def test_the_generator_covers_what_the_round_trip_must_cover() raises:
    var quoted = 0
    var linkages = List[Bool](length=2, fill=False)
    var booleans = List[Bool](length=2, fill=False)
    var kinds = List[Bool](length=6, fill=False)
    var results = List[Bool](length=3, fill=False)
    for m in generated():
        for f in funcs(m):
            quoted += Int(not is_word(f.name))
            linkages[f.linkage] = True
            results[min(len(f.results), 2)] = True
            for op in top_ops(f):
                for a in op.attrs:
                    if a.kind() == WORD:
                        booleans[Int(a.text() == "true")] = True
        for e in m.locs.entries:
            var k: Int
            match e.loc:
                case .unknown():
                    k = 0
                case .range(_):
                    k = 1
                case .name(_):
                    k = 2
                case .call_site(_):
                    k = 3
                case .fused(_):
                    k = 4
                case .derived(_):
                    k = 5
            kinds[k] = True
    assert_true(
        all(linkages), "round trips need internal and exported functions"
    )
    assert_true(
        quoted > 10
        and booleans == [True, True]
        and kinds == List[Bool](length=6, fill=True)
        and results == [True, True, True]
    )


def sorted_unique(var xs: List[String]) -> List[String]:
    """`xs`, sorted, each once."""
    sort(xs)
    var out = List[String]()
    for x in xs:
        if len(out) == 0 or out[len(out) - 1] != x:
            out.append(x)
    return out^


def test_the_generator_makes_every_op_with_every_set_of_flags() raises:
    var seen = List[String]()
    for m in generated():
        for f in funcs(m):
            for op in top_ops(f):
                if op.name == "call":
                    seen.append(op.name)
                elif op.name in memory_ops():
                    seen.extend(memory_variants(op))
                elif op.name != "const":
                    var s = op.name
                    for a in op.attrs:
                        s += String(" ", a)
                    seen.append(s^)
    var want = List[String]()
    var ops: List[String] = ["add", "sub", "mul"]
    for op in ops:
        for flags in wrap_flag_sets():
            var s = op
            for f in flags:
                s += String(" ", f)
            want.append(s^)
    var plain: List[String] = [
        "freeze",
        "poison",
        "br",
        "cond_br",
        "ret",
        "unreachable",
        "select",
        "call",
    ]
    want.extend(plain^)
    want.extend(memory_ops())
    var variants: List[String] = [
        "alloca count",
        "alloca align",
        "alloca ptr",
        "alloca float",
        "load volatile",
        "load align",
        "load ptr",
        "store volatile",
        "store align",
        "fieldaddr index",
    ]
    want.extend(variants^)
    for p in predicates():
        want.append(String("icmp ", p))
    want.extend(bitwise_ops())
    want.extend(shift_ops())
    want.extend(width_changes())
    for d in division_ops():
        want.append(d[0])
        if d[1]:
            want.append(String(d[0], " exact"))
    var got = sorted_unique(seen^)
    var expected = sorted_unique(want^)
    assert_true(
        got == expected,
        String(", ").join(got) + " != " + String(", ").join(expected),
    )


def memory_ops() -> List[String]:
    """The pointer and memory ops of the generator (#97)."""
    return [
        "alloca",
        "ptradd",
        "fieldaddr",
        "load",
        "store",
        "memcpy",
        "memmove",
        "memset",
    ]


def memory_variants(op: Op) -> List[String]:
    """The memory op `op`'s name, and its name with each of its variants
    that the generator must make: an allocation of a count, an alignment,
    a pointer or a float type, an access that is volatile, aligned or of a
    pointer, and a field address with an index."""
    var out: List[String] = [op.name]
    for i in range(len(op.attrs)):
        ref a = op.attrs[i]
        if a.is_word("volatile"):
            out.append(String(op.name, " volatile"))
        elif a.is_app("align"):
            out.append(String(op.name, " align"))
        elif op.name == "alloca" and i == 1 and a.text().startswith("ptr"):
            out.append("alloca ptr")
        elif op.name == "alloca" and i == 1 and a.text().startswith("f"):
            out.append("alloca float")
        elif op.name == "alloca" and a.kind() == INT:
            out.append("alloca count")
    if op.name == "load" and len(op.results) == 1:
        if op.results[0].ty.name == "ptr":
            out.append("load ptr")
    if op.name == "fieldaddr" and len(op.operands) == 2:
        out.append("fieldaddr index")
    return out^


def permutes(own: List[String], args: List[String]) -> Bool:
    """Whether `args` passes `own` again, in another order: a permutation
    of two or more arguments that is not the identity."""
    var moved = args != own
    var a = args.copy()
    var o = own.copy()
    sort(a)
    sort(o)
    return len(own) >= 2 and moved and a == o


def test_the_generator_makes_loops_joins_and_block_arguments() raises:
    """The shapes of control flow that the generator makes, each at least
    five times: functions of one block and of four or more, a block of two
    or more arguments, branches back to an earlier block, to the branch's
    own block and forward past the next one, one value passed to two
    arguments, a block's own arguments passed back to it in another order,
    a `cond_br` with both successors one block, and a `cond_br` on a block
    argument."""
    var seen = List[Int](length=10, fill=0)
    for m in generated():
        for f in funcs(m):
            ref blocks = f.body.blocks
            seen[0] += Int(len(blocks) == 1)
            seen[1] += Int(len(blocks) >= 4)
            for k in range(len(blocks)):
                ref b = blocks[k]
                seen[2] += Int(len(b.params) >= 2)
                if len(b.ops) == 0:
                    continue
                ref term = b.ops[len(b.ops) - 1]
                var own = List[String]()
                for d in b.params:
                    own.append(d.name)
                for s in term.succs:
                    var t = -1
                    for i in range(len(blocks)):
                        if blocks[i].label == s.label:
                            t = i
                            break
                    assert_true(t >= 0, "a block of the function")
                    seen[3] += Int(t < k)
                    seen[4] += Int(t == k)
                    seen[5] += Int(t > k + 1)
                    var args = sorted_unique(s.args.copy())
                    seen[6] += Int(len(args) < len(s.args))
                    seen[7] += Int(t == k and permutes(own, s.args))
                if len(term.operands) == 1 and term.name == "cond_br":
                    seen[8] += Int(term.succs[0].label == term.succs[1].label)
                    seen[9] += Int(term.operands[0] in own)
    for i in range(len(seen)):
        assert_true(seen[i] >= 5, String("seen[", i, "] = ", seen[i]))


def widths_of(f_index: Int, m: Module) -> Dict[String, UInt32]:
    """The width of each value of the `f_index`-th function of `m`."""
    var f = funcs(m)[f_index].copy()
    var types = Dict[String, UInt32]()
    for d in f.params:
        types[d.name] = int_width(d.ty).value()
    for b in f.body.blocks:
        for d in b.params:
            types[d.name] = int_width(d.ty).value()
        for o in b.ops:
            for d in o.results:
                var w = int_width(d.ty)
                if w:
                    types[d.name] = w.value()
    return types^


@fieldwise_init
struct Use(Copyable, Movable):
    """An op's name, and the widths of its operands and results."""

    var name: String
    """The op's name."""
    var operands: List[UInt32]
    """The widths of its operands."""
    var results: List[UInt32]
    """The widths of its results."""


def generated_uses(names: List[String]) raises -> List[Use]:
    """Each op named in `names` that the generator makes, as the widths of
    its operands and the widths of its results."""
    var out = List[Use]()
    for m in generated():
        var fs = funcs(m)
        for k in range(len(fs)):
            var types = widths_of(k, m)
            for op in top_ops(fs[k]):
                if op.name not in names:
                    continue
                var operands = List[UInt32]()
                for x in op.operands:
                    operands.append(types[x])
                var results = List[UInt32]()
                for d in op.results:
                    results.append(int_width(d.ty).value())
                out.append(Use(op.name, operands^, results^))
    return out^


def test_the_generator_changes_widths_only_where_validation_allows() raises:
    var changes = generated_uses(width_changes())
    for c in changes:
        var m = c.operands[0]
        var n = c.results[0]
        var ok = n < m if c.name == "trunc" else m < n
        assert_true(ok, String(c.name, " from i", m, " to i", n))
    for op in width_changes():
        var to_i1 = False
        var from_i1 = False
        var count = 0
        for c in changes:
            if c.name != op:
                continue
            count += 1
            to_i1 = to_i1 or c.results[0] == 1
            from_i1 = from_i1 or c.operands[0] == 1
        assert_true(to_i1 if op == "trunc" else from_i1, op)
        assert_true(count > 20, op)


def kind(w: UInt32) -> Int:
    """`i1`, a width the backend lowers, another width up to `i64`, one
    above `i64`, and one above `i1024`, which `width` gives only near
    `MAX_WIDTH`."""
    if w == 1:
        return 0
    if w == 8 or w == 16 or w == 32 or w == 64:
        return 1
    if w <= 63:
        return 2
    if w <= 1024:
        return 3
    return 4


def test_the_generator_compares_and_selects_at_every_kind_of_width() raises:
    var compared = List[Int](length=5, fill=0)
    var selected = List[Int](length=5, fill=0)
    for u in generated_uses(["icmp"]):
        assert_equal(len(u.operands), 2, "icmp of two")
        var a = u.operands[0]
        var b = u.operands[1]
        assert_true(
            a == b and u.results == [UInt32(1)], "icmp of one type to i1"
        )
        compared[kind(a)] += 1
    for u in generated_uses(["select"]):
        assert_equal(len(u.operands), 3, "select of three")
        var c = u.operands[0]
        var a = u.operands[1]
        var b = u.operands[2]
        assert_true(
            c == 1 and a == b and u.results == [a], "select of one type"
        )
        selected[kind(a)] += 1
    for i in range(5):
        assert_true(compared[i] > 0, String("icmp at kind ", i))
        assert_true(selected[i] > 0, String("select at kind ", i))


def relayout(text: String, mut rng: Rng) -> String:
    """Rewrites the layout of a text outside its strings: each space or line
    feed becomes other whitespace or a comment, and the final line feed may
    go."""
    var spaces: List[String] = [" ", "  ", "\t", ' // c "x" \\\n', "\n\n"]
    var lines: List[String] = ["\n", "\n\n", " // é\n", "\t\n "]
    var chars = List[String]()
    for c in text.codepoint_slices():
        chars.append(String(c))
    var out = String()
    var in_string = False
    var i = 0
    while i < len(chars):
        var c = chars[i]
        i += 1
        if c == '"':
            in_string = not in_string
        elif c == "\\" and in_string:
            out += c
            if i < len(chars):
                out += chars[i]
                i += 1
            continue
        elif c == " " and not in_string:
            out += spaces[pick(rng, len(spaces))]
            continue
        elif c == "\n" and i == len(chars) and rng.one_in(2):
            continue
        elif c == "\n":
            out += lines[pick(rng, len(lines))]
            continue
        out += c
    return out^


def test_layout_that_is_not_canonical_parses_to_the_same_module() raises:
    var reg = core_registry()
    var rng = Rng(7)
    var ms = generated()
    for seed in range(200):
        var text = relayout(print_module(ms[seed]), rng)
        var back = parse(text, reg)
        assert_true(back == ms[seed], String("seed ", seed, "\n", text))


def parse_never_panics(text: String, reg: Registry) raises:
    """Parses `text`; if it parses, checks that its module round-trips and
    that verifying it does not panic."""
    var m = parse_round_trips(text.as_bytes(), reg)
    if m:
        _ = verify(m.value(), reg)


def test_the_parser_never_panics_on_mutated_texts() raises:
    var reg = core_registry()
    var rng = Rng(42)
    var pieces: List[String] = [
        "%",
        "^",
        "@",
        '"',
        "\\",
        "(",
        ")",
        "{",
        "}",
        ",",
        ":",
        "=",
        "->",
        "...",
        "-",
        "0",
        "9",
        "i8",
        "sext",
        "const",
        "add",
        "ret",
        "locs",
        "\n",
        "\r",
        "\u202e",
    ]
    var ms = generated()
    for k in range(300):
        var text = print_module(ms[k])
        var base = List[String]()
        for c in text.codepoint_slices():
            base.append(String(c))
        for _ in range(20):
            var chars = base.copy()
            for _ in range(Int(1 + rng.below(3))):
                var at = Int(rng.below(UInt64(len(chars) + 1)))
                var c = rng.below(3)
                if c == 0 and at < len(chars):
                    _ = chars.pop(at)
                elif c == 1:
                    var piece = pieces[pick(rng, len(pieces))]
                    var j = at
                    for p in piece.codepoint_slices():
                        chars.insert(j, String(p))
                        j += 1
                elif at < len(chars):
                    var piece = pieces[pick(rng, len(pieces))]
                    for p in piece.codepoint_slices():
                        chars[at] = String(p)
                        break
            parse_never_panics(String("").join(chars), reg)


def test_the_parser_never_panics_on_random_token_soup() raises:
    var reg = core_registry()
    var rng = Rng(1)
    for _ in range(20_000):
        parse_never_panics(token_soup(rng), reg)
    for _ in range(5_000):
        var bytes = random_bytes(rng)
        try:
            _ = parse_bytes(bytes, reg)
        except:
            pass


def test_strings_round_trip_through_every_escape() raises:
    var reg = core_registry()
    var rng = Rng(3)
    for _ in range(2_000):
        var s = String()
        for _ in range(Int(rng.below(8))):
            var c = Codepoint.from_u32(UInt32(rng.below(0x2_0000)))
            if c:
                s += String(c.value())
        var text = String("locs {\n  @0 = name(", quote(s), ")\n}\n")
        var m = parse(text, reg)
        assert_true(m.locs.entries[0].loc == Location.name(s), quote(s))
        assert_equal(print_module(m), text)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
