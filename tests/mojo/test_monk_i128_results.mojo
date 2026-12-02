"""`i128` among several results (pmatos/funk#21, pmatos/funk#31), run natively and checked
against Rust's `i128` arithmetic: the port of funk's
`crates/funk/tests/i128_results.rs`. A function returns its results as
System V returns a structure (ADR-2026-10-30-1232): one `i128` alone in
`%rdx:%rax`, and next to any other result in the caller's result area, at
an offset that is a multiple of 16, its low half first. The area's address
is the call's first argument, so an `i128` argument may find no pair of
registers left and go on the stack
(`docs/decisions/x86-64-backend-abi.md#arguments`).
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_common import (
    boundaries,
    build,
    expect,
    module,
    parse_signed,
    run,
    spell,
    strip_prefix,
    strip_suffix,
    wrap,
)
from monk_common_b import checked_add

comptime VALUES: List[Int128] = [
    0,
    1,
    -1,
    Int128(1) << 127,
    ~(Int128(1) << 127),
    (Int128(1) << 63) - 1,
    Int128(1) << 63,
    -(Int128(1) << 63),
    -(Int128(1) << 63) - 1,
    (Int128(1) << 64) - 1,
    Int128(1) << 64,
    (Int128(1) << 64) + 1,
    -(Int128(1) << 64),
    0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210,
]
"""The boundary bit patterns of `i128`, values on either side of `2^63`
and `2^64` and their negations, and a value with every half distinct."""

comptime K: Int128 = 1_000_003
"""What `@spillN` folds its arguments with: multiply, then add the next."""


def func(
    name: String, params: String, results: String, lines: List[String]
) -> String:
    """The text of `func @name(params) -> results` with the lines `lines`:
    an op at `@0`, or a block's label, which starts with `^`."""
    var text = String(
        "func @", name, "(", params, ") -> ", results, " {\n^entry:\n"
    )
    for l in lines:
        if l.startswith("^"):
            text += String(l, "\n")
        else:
            text += String("  ", l, " @0\n")
    return text + "}\n"


def params(ws: List[UInt32]) -> String:
    """`%p0: iW0, %p1: iW1, ...`."""
    var ps = List[String]()
    for k in range(len(ws)):
        ps.append(String("%p", k, ": i", ws[k]))
    return String(", ").join(ps)


def types(ws: List[UInt32]) -> String:
    """`iW0, iW1, ...`."""
    var ts = List[String]()
    for w in ws:
        ts.append(String("i", w))
    return String(", ").join(ts)


def reversed_of(ws: List[UInt32]) -> List[UInt32]:
    var rev = List[UInt32]()
    for k in reversed(range(len(ws))):
        rev.append(ws[k])
    return rev^


def inc(w: UInt32, x: Int128) -> Int128:
    """`x + 1` at `iW`, wrapped."""
    if w == 128:
        return x + 1
    return wrap(w, x + 1)


def value(w: UInt32, k: Int, r: Int) -> Int128:
    """The value of `iW` that parameter `k` takes in run `r`: each width
    runs through its boundary values, and `i128` through `VALUES`."""
    if w == 128:
        var vs = materialize[VALUES]()
        return vs[(k * 5 + r) % len(vs)]
    var b = boundaries(w)
    return b[(k + r) % len(b)]


def check(
    exe: String,
    name: String,
    ws: List[UInt32],
    vs: List[Int128],
    outs: List[UInt32],
    want: List[Int128],
) raises:
    """Runs `@name` on `vs`, of the widths `ws`, and checks that it prints
    `want`, of the widths `outs`."""
    var argv: List[String] = [name]
    for k in range(len(ws)):
        argv.append(spell(ws[k], vs[k]))
    var spelled = List[String]()
    for k in range(len(outs)):
        spelled.append(spell(outs[k], want[k]))
    expect(exe, argv, spelled)


def shape_widths() -> List[List[UInt32]]:
    """Result lists with an `i128` first, in the middle, last, next to an
    `i64` in either order, twice, among three narrower results, twice among
    narrower ones, and alone."""
    return [
        [128, 8, 1],
        [1, 128, 8],
        [64, 16, 128],
        [128, 64],
        [64, 128],
        [128, 128],
        [1, 128, 8, 16],
        [128, 32, 128, 1],
        [128],
    ]


def one(w: UInt32) -> String:
    return "true" if w == 1 else "1"


def shape(n: Int, ws: List[UInt32]) -> List[String]:
    """`@retN`, which returns each of its parameters, of the widths `ws`,
    plus one, and `@useN`, which calls it and returns its results
    reversed, each plus one again."""
    var ret = List[String]()
    var rs = List[String]()
    for k in range(len(ws)):
        ret.append(String("%c", k, ": i", ws[k], " = const ", one(ws[k])))
        ret.append(String("%r", k, ": i", ws[k], " = add %p", k, ", %c", k))
        rs.append(String("%r", k))
    ret.append(String("ret ", String(", ").join(rs)))
    var defs = List[String]()
    var ps = List[String]()
    for k in range(len(ws)):
        defs.append(String("%r", k, ": i", ws[k]))
        ps.append(String("%p", k))
    var caller: List[String] = [
        String(
            String(", ").join(defs),
            " = call @ret",
            n,
            " ",
            String(", ").join(ps),
        )
    ]
    for k in range(len(ws)):
        caller.append(String("%c", k, ": i", ws[k], " = const ", one(ws[k])))
        caller.append(String("%s", k, ": i", ws[k], " = add %r", k, ", %c", k))
    var ss = List[String]()
    for k in reversed(range(len(ws))):
        ss.append(String("%s", k))
    caller.append(String("ret ", String(", ").join(ss)))
    return [
        func(String("ret", n), params(ws), types(ws), ret),
        func(String("use", n), params(ws), types(reversed_of(ws)), caller),
    ]


def shapes() -> List[String]:
    var funcs = List[String]()
    var all = shape_widths()
    for n in range(len(all)):
        funcs.extend(shape(n, all[n]))
    return funcs^


def test_an_i128_result_comes_back_wherever_it_is_among_others() raises:
    var exe = build("i128-results", module(shapes()))
    var all = shape_widths()
    for n in range(len(all)):
        ref ws = all[n]
        var rev = reversed_of(ws)
        for r in range(len(materialize[VALUES]())):
            var vs = List[Int128]()
            var once = List[Int128]()
            for k in range(len(ws)):
                vs.append(value(ws[k], k, r))
                once.append(inc(ws[k], vs[k]))
            check(exe, String("@ret", n), ws, vs, ws, once)
            var twice = List[Int128]()
            for k in reversed(range(len(ws))):
                twice.append(inc(ws[k], once[k]))
            check(exe, String("@use", n), ws, vs, rev, twice)


def test_an_i128_result_passes_on_as_an_argument_and_among_results() raises:
    """`@chain` passes an `i128` result of one call on to the next, as an
    argument and next to other results: `@ret3` gives `x + 1` and `a + 1`,
    `@ret4` `a + 2` and `x + 2`, and `@ret5` `x + 3` and `x + 2`."""
    var chain = func(
        "chain",
        "%x: i128, %a: i64",
        "i64, i128, i128",
        [
            "%p: i128, %q: i64 = call @ret3 %x, %a",
            "%r: i64, %s: i128 = call @ret4 %q, %p",
            "%t: i128, %u: i128 = call @ret5 %s, %p",
            "ret %r, %t, %u",
        ],
    )
    var funcs = shapes()
    funcs.append(chain)
    var exe = build("i128-results-chain", module(funcs))
    var vs = materialize[VALUES]()
    for r in range(len(vs)):
        var x = vs[r]
        var a = value(64, 1, r)
        var want: List[Int128] = [wrap(64, a + 2), x + 3, x + 2]
        check(exe, "@chain", [128, 64], [x, a], [64, 128, 128], want)


def spill_widths() -> List[List[UInt32]]:
    """Parameter lists of calls whose results go in memory, so that the
    area's address takes `%rdi`: an `i128` after four `i64`s finds only
    `%r9` left; three `i128`s fill `%rsi` to `%r8`, and the third goes on
    the stack; an `i64` and three `i128`s, five `i64`s and an `i128`, two
    `i128`s, an `i64` and an `i128`; six `i64`s, so that an `i128` after
    them goes on the stack past a hole; and a mix of widths."""
    return [
        [64, 64, 64, 64, 128],
        [128, 128, 128],
        [64, 128, 128, 128],
        [64, 64, 64, 64, 64, 128],
        [128, 128, 64, 128],
        [64, 64, 64, 64, 64, 64, 128, 64],
        [1, 128, 16, 128, 32, 128, 64, 128],
    ]


def spill(n: Int, ws: List[UInt32]) -> List[String]:
    """`@spillN`, which folds its parameters, of the widths `ws` reversed,
    and returns the fold, its low 8 bits and its last `i128` parameter; and
    `@spill_callN`, which adds one to each of its parameters, of the widths
    `ws`, passes them to it in reverse order, and returns its last `i128`,
    the `i8` and the sum of the two `i128`s. So the two lay out different
    lists, each after the area's address."""
    var rev = reversed_of(ws)
    var callee: List[String] = [
        "%acc0: i128 = const 0",
        String("%k: i128 = const ", K),
    ]
    var last = String()
    for k in range(len(rev)):
        var x = String("%p", k)
        if rev[k] == 128:
            last = String("%p", k)
        else:
            callee.append(String("%x", k, ": i128 = sext %p", k))
            x = String("%x", k)
        callee.append(String("%m", k, ": i128 = mul %acc", k, ", %k"))
        callee.append(String("%acc", k + 1, ": i128 = add %m", k, ", ", x))
    var acc = String("%acc", len(rev))
    callee.append(String("%t: i8 = trunc ", acc))
    callee.append(String("ret ", acc, ", %t, ", last))
    var caller = List[String]()
    for k in range(len(ws)):
        caller.append(String("%one", k, ": i", ws[k], " = const ", one(ws[k])))
        caller.append(
            String("%q", k, ": i", ws[k], " = add %p", k, ", %one", k)
        )
    var args = List[String]()
    for k in reversed(range(len(ws))):
        args.append(String("%q", k))
    caller.append(
        String(
            "%a: i128, %t: i8, %l: i128 = call @spill",
            n,
            " ",
            String(", ").join(args),
        )
    )
    caller.append("%s: i128 = add %a, %l")
    caller.append("ret %l, %t, %s")
    return [
        func(String("spill", n), params(rev), "i128, i8, i128", callee),
        func(String("spill_call", n), params(ws), "i128, i8, i128", caller),
    ]


def folded(ws: List[UInt32], vs: List[Int128]) raises -> List[Int128]:
    """What `@spillN` returns for `vs`, of the widths `ws`, in its order."""
    var acc = Int128(0)
    for x in vs:
        acc = acc * K + x
    for k in reversed(range(len(ws))):
        if ws[k] == 128:
            return [acc, wrap(8, acc & 0xFF), vs[k]]
    raise Error("no i128 parameter")


def test_the_area_s_address_moves_i128_arguments_to_the_stack() raises:
    var all = spill_widths()
    var funcs = List[String]()
    for n in range(len(all)):
        funcs.extend(spill(n, all[n]))
    var exe = build("i128-results-spill", module(funcs))
    for n in range(len(all)):
        ref ws = all[n]
        var rev = reversed_of(ws)
        for r in range(len(materialize[VALUES]())):
            var vs = List[Int128]()
            for k in range(len(ws)):
                vs.append(value(ws[k], k, r))
            var rvs = List[Int128]()
            for k in reversed(range(len(vs))):
                rvs.append(vs[k])
            var outs: List[UInt32] = [128, 8, 128]
            var name = String("@spill", n)
            check(exe, name, rev, rvs, outs, folded(rev, rvs))
            var plus = List[Int128]()
            for k in range(len(rev)):
                plus.append(inc(rev[k], rvs[k]))
            var f = folded(rev, plus)
            var want: List[Int128] = [f[2], f[1], f[0] + f[2]]
            check(exe, String("@spill_call", n), ws, vs, outs, want)


def test_recursion_returns_i128s_among_several_results() raises:
    """`@fibs` steps `(a, b)` to `(b, a + b)` `n` times by calling itself
    on `n - 1`, and returns the pair around how many steps it took. Each
    call passes two `i128`s in registers after the area's address and
    returns two in the area, 20 deep at most."""
    var fibs = func(
        "fibs",
        "%n: i64, %a: i128, %b: i128",
        "i128, i64, i128",
        [
            "%zero: i64 = const 0",
            "%done: i1 = icmp sle %n, %zero",
            "cond_br %done, ^base, ^step",
            "^base:",
            "ret %a, %n, %b",
            "^step:",
            "%one: i64 = const 1",
            "%m: i64 = sub %n, %one",
            "%c: i128 = add %a, %b",
            "%x: i128, %k: i64, %y: i128 = call @fibs %m, %b, %c",
            "%k1: i64 = add %k, %one",
            "ret %x, %k1, %y",
        ],
    )
    var exe = build("i128-results-fibs", module([fibs]))
    var seeds: List[Int128] = [
        1,
        (Int128(1) << 64) + 3,
        Int128(1) << 63,
        -1,
        ~(Int128(1) << 127),
    ]
    for s in seeds:
        var a = Int128(0)
        var b = s
        for n in range(21):
            var ws: List[UInt32] = [64, 128, 128]
            var outs: List[UInt32] = [128, 64, 128]
            check(exe, "@fibs", ws, [Int128(n), 0, s], outs, [a, Int128(n), b])
            var c = a + b
            a = b
            b = c


def values(exe: String, args: List[String]) raises -> List[String]:
    """Runs `exe` with `args` and returns the values it prints."""
    var ran = run(exe, args)
    assert_true(ran.status == 0 and ran.stderr == "", ran.stdout)
    guard case .Some(head) = strip_prefix(ran.stdout, '{"values":["') else:
        raise Error(ran.stdout)
    guard case .Some(inner) = strip_suffix(head, '"]}\n') else:
        raise Error(ran.stdout)
    var vs = List[String]()
    for v in inner.split('","'):
        vs.append(String(v))
    return vs^


def test_poison_and_a_frozen_value_among_i128_results() raises:
    """Native code holds no poison: `@poison` returns `x + 1` with `nsw`,
    some `i128` when that overflows, between two defined results, and
    `@frozen` a frozen `x + max` twice, which must be one value in both
    places of the area, as `@frozen_use` checks."""
    var max = ~(Int128(1) << 127)
    var poison = func(
        "poison",
        "%x: i128, %a: i8",
        "i8, i128, i1",
        [
            "%one: i128 = const 1",
            "%p: i128 = add nsw %x, %one",
            "%t: i1 = const true",
            "ret %a, %p, %t",
        ],
    )
    var frozen = func(
        "frozen",
        "%x: i128",
        "i128, i8, i128",
        [
            String("%big: i128 = const ", max),
            "%p: i128 = add nsw %x, %big",
            "%f: i128 = freeze %p",
            "%c: i8 = const 7",
            "ret %f, %c, %f",
        ],
    )
    var frozen_use = func(
        "frozen_use",
        "%x: i128",
        "i128, i8",
        [
            "%a: i128, %c: i8, %b: i128 = call @frozen %x",
            "%d: i128 = sub %a, %b",
            "ret %d, %c",
        ],
    )
    var exe = build("i128-results-poison", module([poison, frozen, frozen_use]))
    var all = materialize[VALUES]()
    for r in range(len(all)):
        var x = all[r]
        var a = value(8, 0, r)
        var vs = values(exe, ["@poison", String(x), String(a)])
        assert_equal(vs[0], String(a))
        assert_equal(vs[2], "true")
        if case .Some(p) = checked_add(x, 1):
            assert_equal(vs[1], String(p))
        else:
            assert_true(Bool(parse_signed(vs[1], 128)), String(", ").join(vs))
        vs = values(exe, ["@frozen", String(x)])
        assert_equal(vs[1], "7", String(x))
        assert_equal(vs[2], vs[0], String(x))
        if case .Some(f) = checked_add(x, max):
            assert_equal(vs[0], String(f))
        expect(exe, ["@frozen_use", String(x)], ["0", "7"])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
