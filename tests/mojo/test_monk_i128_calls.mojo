"""`i128` across calls and branches (pmatos/funk#21), run natively and checked against
Rust's `i128` arithmetic: the port of funk's
`crates/funk/tests/i128_calls.rs`. An `i128` argument takes two registers
when two are left, and otherwise 16 bytes of the stack, aligned to 16,
while a later narrower argument still takes a register that it left; an
`i128` result comes back in `%rdx:%rax`
(`docs/decisions/x86-64-backend-abi.md#arguments`). Block arguments move
both halves of an `i128` in one parallel move
(`docs/decisions/x86-64-backend-lowering.md#lowering-i128`).
"""

from std.testing import TestSuite

from monk_common import boundaries, build, expect, module, spell, wrap

comptime WIDE: List[Int128] = [
    Int128(1) << 127,
    -(Int128(1) << 64),
    -1,
    0,
    1,
    (Int128(1) << 64) - 1,
    0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210,
    ~(Int128(1) << 127),
]
"""Values of `i128` on both sides of the 64-bit boundary."""


def func(
    name: String, params: String, result: String, lines: List[String]
) -> String:
    """The text of `func @name(params) -> result` with the lines `lines`: an
    op at `@0`, or a block's label, which starts with `^`."""
    var text = String(
        "func @", name, "(", params, ") -> ", result, " {\n^entry:\n"
    )
    for l in lines:
        if l.startswith("^"):
            text += String(l, "\n")
        else:
            text += String("  ", l, " @0\n")
    return text + "}\n"


def lines(ls: List[String]) -> List[String]:
    return ls.copy()


comptime K: Int128 = 1_000_003
"""What the callee folds its arguments with: multiply, then add the next."""


def layouts() -> List[List[UInt32]]:
    """Parameter lists that put `i128`s in registers, on the stack, after a
    hole, and before a narrower argument that takes the register they
    left."""
    return [
        [128, 128, 128],
        [128, 128, 128, 128],
        [64, 64, 64, 64, 64, 128, 64],
        [64, 64, 64, 64, 64, 64, 64, 128, 64],
        [64, 128, 128, 128],
        [128, 64, 128, 64, 128, 64, 128, 8, 128],
        [1, 128, 16, 128, 32, 128, 64, 128],
        [128, 128, 128, 1, 128, 8, 8, 128],
    ]


def params(ws: List[UInt32]) -> String:
    var ps = List[String]()
    for k in range(len(ws)):
        ps.append(String("%p", k, ": i", ws[k]))
    return String(", ").join(ps)


def pair(n: Int, ws: List[UInt32]) -> List[String]:
    """`@calleeN`, which folds its parameters, of the widths `ws` reversed,
    and `@callN`, which adds one to each of its parameters, of the widths
    `ws`, and passes them to it in reverse order. So the two lay out
    different lists, and an argument in the wrong place, or read from the
    wrong half, changes the result."""
    var rev = List[UInt32]()
    for k in reversed(range(len(ws))):
        rev.append(ws[k])
    var callee: List[String] = [
        "%acc0: i128 = const 0",
        String("%k: i128 = const ", K),
    ]
    for k in range(len(rev)):
        var x = String("%p", k)
        if rev[k] != 128:
            callee.append(String("%x", k, ": i128 = sext %p", k))
            x = String("%x", k)
        callee.append(String("%m", k, ": i128 = mul %acc", k, ", %k"))
        callee.append(String("%acc", k + 1, ": i128 = add %m", k, ", ", x))
    callee.append(String("ret %acc", len(rev)))
    var caller = List[String]()
    for k in range(len(ws)):
        var one = "true" if ws[k] == 1 else "1"
        caller.append(String("%one", k, ": i", ws[k], " = const ", one))
        caller.append(
            String("%q", k, ": i", ws[k], " = add %p", k, ", %one", k)
        )
    var args = List[String]()
    for k in reversed(range(len(ws))):
        args.append(String("%q", k))
    caller.append(
        String("%r: i128 = call @callee", n, " ", String(", ").join(args))
    )
    caller.append("ret %r")
    return [
        func(String("callee", n), params(rev), "i128", callee),
        func(String("call", n), params(ws), "i128", caller),
    ]


def value(w: UInt32, k: Int, r: Int) -> Int128:
    """The value of `iW` that parameter `k` takes in run `r`: each width
    runs through its boundary values, and `i128` through `WIDE`."""
    if w == 128:
        var wide = materialize[WIDE]()
        return wide[(k * 3 + r) % len(wide)]
    var b = boundaries(w)
    return b[(k + r) % len(b)]


def test_i128_arguments_pass_in_registers_and_on_the_stack_in_every_layout() raises:
    var all = layouts()
    var funcs = List[String]()
    for n in range(len(all)):
        funcs.extend(pair(n, all[n]))
    var exe = build("i128-call-layouts", module(funcs))
    for n in range(len(all)):
        ref ws = all[n]
        for r in range(len(materialize[WIDE]())):
            var vs = List[Int128]()
            var plus = List[Int128]()
            for k in range(len(ws)):
                vs.append(value(ws[k], k, r))
                if ws[k] == 128:
                    plus.append(vs[k] + 1)
                else:
                    plus.append(wrap(ws[k], vs[k] + 1))
            var want = Int128(0)
            for k in reversed(range(len(plus))):
                want = want * K + plus[k]
            var args: List[String] = [String("@call", n)]
            for k in range(len(ws)):
                args.append(spell(ws[k], vs[k]))
            expect(exe, args, [String(want)])


def test_recursion_returns_i128_results() raises:
    """`n!` and the `n`-th Fibonacci number at `i128`, wrapped: `34!` is
    past `2^127`, and each call returns its result in `%rdx:%rax`."""
    var fact = (
        "func @fact(%n: i128) -> i128 {\n^entry:\n  %zero: i128 = const 0 @0\n "
        " %one: i128 = const 1 @0\n  %done: i1 = icmp sle %n, %zero @0\n "
        " cond_br %done, ^base, ^step @0\n^base:\n  ret %one @0\n^step:\n  %m:"
        " i128 = sub %n, %one @0\n  %f: i128 = call @fact %m @0\n  %r: i128 ="
        " mul %n, %f @0\n  ret %r @0\n}\n"
    )
    var fib = (
        "func @fib(%n: i128, %big: i128) -> i128 {\n^entry:\n  %one: i128 ="
        " const 1 @0\n  %two: i128 = const 2 @0\n  %small: i1 = icmp slt %n,"
        " %two @0\n  cond_br %small, ^base, ^step @0\n^base:\n  %b: i128 = mul"
        " %n, %big @0\n  ret %b @0\n^step:\n  %m: i128 = sub %n, %one @0\n  %l:"
        " i128 = sub %n, %two @0\n  %a: i128 = call @fib %m, %big @0\n  %c:"
        " i128 = call @fib %l, %big @0\n  %r: i128 = add %a, %c @0\n  ret %r"
        " @0\n}\n"
    )
    var exe = build(
        "i128-recursion",
        String(fact, "\n", fib, "\nlocs {\n  @0 = unknown\n}\n"),
    )
    var f = Int128(1)
    for n in range(41):
        if n > 0:
            f = f * Int128(n)
        expect(exe, ["@fact", String(n)], [String(f)])
    var fibs: List[Int128] = [0, 1]
    for k in range(2, 21):
        fibs.append(fibs[k - 1] + fibs[k - 2])
    for n in [0, 1, 2, 10, 20]:
        var bigs: List[Int128] = [1, (Int128(1) << 64) + 3, ~(Int128(1) << 127)]
        for big in bigs:
            var want = fibs[n] * big
            var args: List[String] = ["@fib", String(n), String(big)]
            expect(exe, args, [String(want)])


def test_block_arguments_move_both_halves_round_loops() raises:
    """Block arguments at `i128`: a swap and a rotation of three round a
    loop, next to an `i8` argument that counts down, and a loop that
    sums."""
    var swap = func(
        "swap",
        "%a: i128, %b: i128, %n: i8",
        "i128",
        lines(
            [
                "%zero: i8 = const 0",
                "%one: i8 = const 1",
                "br ^loop(%a, %b, %n)",
                "^loop(%x: i128, %y: i128, %i: i8):",
                "%more: i1 = icmp ne %i, %zero",
                "%j: i8 = sub %i, %one",
                "cond_br %more, ^loop(%y, %x, %j), ^done",
                "^done:",
                "ret %x",
            ]
        ),
    )
    var rotate = func(
        "rotate",
        "%a: i128, %b: i128, %c: i128, %n: i8",
        "i128",
        lines(
            [
                "%zero: i8 = const 0",
                "%one: i8 = const 1",
                "br ^loop(%n, %a, %b, %c)",
                "^loop(%i: i8, %x: i128, %y: i128, %z: i128):",
                "%more: i1 = icmp ne %i, %zero",
                "%j: i8 = sub %i, %one",
                "cond_br %more, ^loop(%j, %y, %z, %x), ^done",
                "^done:",
                "%k: i128 = const 1000003",
                "%xk: i128 = mul %x, %k",
                "%s: i128 = add %xk, %y",
                "%sk: i128 = mul %s, %k",
                "%t: i128 = add %sk, %z",
                "ret %t",
            ]
        ),
    )
    var sum = func(
        "sum",
        "%step: i128, %n: i8",
        "i128",
        lines(
            [
                "%zero: i8 = const 0",
                "%one: i8 = const 1",
                "%acc0: i128 = const 0",
                "br ^loop(%acc0, %step, %n)",
                "^loop(%acc: i128, %v: i128, %i: i8):",
                "%more: i1 = icmp ne %i, %zero",
                "%next: i128 = add %acc, %v",
                "%j: i8 = sub %i, %one",
                "cond_br %more, ^loop(%next, %v, %j), ^done",
                "^done:",
                "ret %acc",
            ]
        ),
    )
    var exe = build("i128-blocks", module([swap, rotate, sum]))
    var wide = materialize[WIDE]()
    for k in range(len(wide)):
        var a = wide[k]
        var b = wide[(k + 3) % len(wide)]
        var c = wide[(k + 5) % len(wide)]
        var sa = String(a)
        var sb = String(b)
        var sc = String(c)
        for n in [0, 1, 2, 3, 7]:
            var sn = String(n)
            var x = a if n % 2 == 0 else b
            expect(exe, ["@swap", sa, sb, sn], [String(x)])
            var t: List[Int128] = [a, b, c]
            var s = n % 3
            var want = (t[s] * K + t[(s + 1) % 3]) * K + t[(s + 2) % 3]
            expect(exe, ["@rotate", sa, sb, sc, sn], [String(want)])
            expect(exe, ["@sum", sa, sn], [String(a * Int128(n))])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
