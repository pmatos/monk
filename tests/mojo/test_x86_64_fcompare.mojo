"""The tests of funk's `lower/fcompare.rs`."""

from std.testing import TestSuite, assert_equal

from monk_ir.dialects.core.compare import float_predicates
from monk_x86_64.lower.fcompare import predicate

comptime UNORDERED = 2
"""An unordered pair, where funk's test has `None`."""
comptime LESS = -1
"""`Some(Less)`."""
comptime EQUAL = 0
"""`Some(Equal)`."""
comptime GREATER = 1
"""`Some(Greater)`."""


@fieldwise_init
struct Flags(Copyable, ImplicitlyCopyable, Movable):
    """`ZF`, `PF` and `CF`."""

    var zf: Bool
    """The zero flag."""
    var pf: Bool
    """The parity flag."""
    var cf: Bool
    """The carry flag."""


def flags(c: Int) -> Flags:
    """The flags that `ucomis` sets on a pair that compares as `c`."""
    if c == UNORDERED:
        return Flags(True, True, True)
    if c == LESS:
        return Flags(False, False, True)
    if c == EQUAL:
        return Flags(True, False, False)
    return Flags(False, False, False)


def set_(cc: String, f: Flags) raises -> Bool:
    """What `cc` writes on the flags `f`."""
    if cc == "sete":
        return f.zf
    if cc == "setne":
        return not f.zf
    if cc == "setpe":
        return f.pf
    if cc == "setnp":
        return not f.pf
    if cc == "setb":
        return f.cf
    if cc == "setbe":
        return f.cf or f.zf
    if cc == "seta":
        return not f.cf and not f.zf
    if cc == "setae":
        return not f.cf
    raise Error(cc)


def want(p: String, c: Int) raises -> Bool:
    """Whether `p` holds of a pair that compares as `c`."""
    if p == "ord":
        return c != UNORDERED
    if p == "uno":
        return c == UNORDERED
    if c == UNORDERED:
        return p.startswith("u")
    var rest = String(p[byte=1:])
    if rest == "eq":
        return c == EQUAL
    if rest == "ne":
        return c != EQUAL
    if rest == "lt":
        return c == LESS
    if rest == "le":
        return c != GREATER
    if rest == "gt":
        return c == GREATER
    if rest == "ge":
        return c != LESS
    raise Error(p)


def test_each_predicate_reads_the_flags_it_needs() raises:
    """Each predicate, read off the flags of `ucomis` on how `%a` and `%b`
    compare, holds exactly as its name says. `ZF`, `PF` and `CF` are set
    as the instruction sets them for the operands in the order compared."""
    for p in float_predicates():
        var t = predicate(p).value().copy()
        for c in [UNORDERED, LESS, EQUAL, GREATER]:
            var seen = c
            if t.swap and c != UNORDERED:
                seen = -c
            var bits = List[Bool]()
            for cc in t.sets:
                bits.append(set_(cc, flags(seen)))
            var got: Bool
            if t.join == "andb":
                got = True
                for b in bits:
                    got = got and b
            elif t.join == "orb":
                got = False
                for b in bits:
                    got = got or b
            else:
                got = bits[0]
            assert_equal(got, want(p, c), String(p, " on ", c))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
