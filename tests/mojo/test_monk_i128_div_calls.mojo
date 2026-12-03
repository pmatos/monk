"""Division at `i128` (pmatos/funk#22) among several results, as a call's argument and
result, and in recursion, run natively and checked against Rust's `i128`
and `u128` arithmetic; a module whose functions have the names of the
helper's routines
(`docs/decisions/x86-64-backend-lowering.md#division-at-i128`); two object
files that both carry the helper, linked into one program; and the widths
at which the backend divides: the port of funk's
`crates/funk/tests/i128_div_calls.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_common import build, expect, func, module, run, try_build
from monk_common_b import low64, signed, tdiv, trem, unsigned
from monk_run import dir, run_sh, write_file

comptime VALUES: List[Int128] = [
    1,
    -7,
    100,
    Int128(1) << 127,
    (Int128(1) << 127) + 1,
    ~(Int128(1) << 127),
    (Int128(1) << 64) + 3,
    -(Int128(1) << 64) - 1,
    0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210,
]
"""Dividends and divisors of both signs, across `2^64`, near the signed
minimum, and with no UB between any two: no zero, and no `-1` next to the
signed minimum."""


def strings(vs: List[Int128]) -> List[String]:
    var all = List[String]()
    for v in vs:
        all.append(String(v))
    return all^


def test_division_works_among_several_results_and_across_calls() raises:
    """`@divmod` returns its quotient and remainder, two `i128`s, and
    `@udivmod3` returns `i128, i64, i128`: four and five eightbytes, so
    both go in the caller's result area (ADR-2026-10-30-1232). Callers pass
    the results on, as arguments and as results, and `@recompose`
    multiplies them back into the dividend."""
    var funcs: List[String] = [
        func(
            "divmod",
            "%a: i128, %b: i128",
            "i128, i128",
            [
                "%q: i128 = sdiv %a, %b",
                "%r: i128 = srem %a, %b",
                "ret %q, %r",
            ],
        ),
        func(
            "udivmod3",
            "%a: i128, %b: i128",
            "i128, i64, i128",
            [
                "%q: i128 = udiv %a, %b",
                "%r: i128 = urem %a, %b",
                "%t: i64 = trunc %r",
                "ret %q, %t, %r",
            ],
        ),
        func(
            "recompose",
            "%a: i128, %b: i128",
            "i128",
            [
                "%q: i128, %r: i128 = call @divmod %a, %b",
                "%m: i128 = mul %q, %b",
                "%s: i128 = add %m, %r",
                "ret %s",
            ],
        ),
        func(
            "nested",
            "%a: i128, %b: i128, %c: i128",
            "i64, i128",
            [
                "%q: i128 = sdiv %a, %b",
                "%x: i128, %t: i64, %y: i128 = call @udivmod3 %q, %c",
                "%z: i128 = srem %y, %c",
                "ret %t, %z",
            ],
        ),
    ]
    var exe = build("i128-div-results", module(funcs))
    var runs = 0
    var vs = materialize[VALUES]()
    for a in vs:
        for b in vs:
            var ua = unsigned(a)
            var ub = unsigned(b)
            var args = strings([a, b])
            var pair = strings([tdiv(a, b), trem(a, b)])
            expect(exe, ["@divmod", args[0], args[1]], pair)
            expect(exe, ["@recompose", args[0], args[1]], [args[0]])
            var r = signed(ua % ub)
            var three = strings([signed(ua // ub), low64(r), r])
            expect(exe, ["@udivmod3", args[0], args[1]], three)
            for c in vs:
                var q = unsigned(tdiv(a, b))
                var rc = signed(q % unsigned(c))
                var want = strings([low64(rc), trem(rc, c)])
                var all = strings([a, b, c])
                expect(exe, ["@nested", all[0], all[1], all[2]], want)
                runs += 1
    assert_equal(runs, len(vs) * len(vs) * len(vs))


def labels(text: String) -> String:
    """`text` with its block labels written as labels, not as ops."""
    return text.replace("  ^done: @0\n", "^done:\n").replace(
        "  ^more: @0\n", "^more:\n"
    )


def test_division_works_in_recursion() raises:
    """`@digits` counts the decimal digits of an unsigned `i128` by dividing
    it by 10 and recursing, up to 39 deep, and `@up` rebuilds a value from
    its last digit and the recursion's quotient."""
    var funcs: List[String] = [
        labels(
            func(
                "digits",
                "%x: i128",
                "i128",
                [
                    "%ten: i128 = const 10",
                    "%one: i128 = const 1",
                    "%small: i1 = icmp ult %x, %ten",
                    "cond_br %small, ^done, ^more",
                    "^done:",
                    "ret %one",
                    "^more:",
                    "%q: i128 = udiv %x, %ten",
                    "%n: i128 = call @digits %q",
                    "%m: i128 = add %n, %one",
                    "ret %m",
                ],
            )
        ),
        labels(
            func(
                "up",
                "%x: i128",
                "i128",
                [
                    "%ten: i128 = const 10",
                    "%zero: i128 = const 0",
                    "%end: i1 = icmp eq %x, %zero",
                    "cond_br %end, ^done, ^more",
                    "^done:",
                    "ret %zero",
                    "^more:",
                    "%q: i128 = sdiv %x, %ten",
                    "%d: i128 = srem %x, %ten",
                    "%h: i128 = call @up %q",
                    "%s: i128 = mul %h, %ten",
                    "%t: i128 = add %s, %d",
                    "ret %t",
                ],
            )
        ),
    ]
    var exe = build("i128-div-recursion", module(funcs))
    var ten38 = Int128(1)
    for _ in range(38):
        ten38 *= 10
    var cases: List[Int128] = [
        0,
        9,
        10,
        99,
        ~(Int128(1) << 127),
        -1,
        Int128(1) << 127,
        ten38,
        -12345,
    ]
    for v in cases:
        var digits = String(unsigned(v)).byte_length()
        expect(exe, ["@digits", String(v)], [String(digits)])
        expect(exe, ["@up", String(v)], [String(v)])


def body(name: String, ops: List[String]) -> String:
    var lines: List[String] = ["%q: i128 = sdiv %a, %b"]
    lines.extend(ops.copy())
    return func(name, "%a: i128, %b: i128", "i128", lines)


def test_functions_with_the_helper_s_names_build_and_run() raises:
    """Functions named as two of the helper's routines, words that start with
    `_`, and as one of its labels, which koan quotes, keep symbols of their
    own: each divides through the helper and gives what its own body says,
    and a division in another function still calls the helper, not them."""
    var funcs: List[String] = [
        body(
            "__funk_rt_sdiv128",
            ["%one: i128 = const 1", "%r: i128 = add %q, %one", "ret %r"],
        ),
        body(
            "__funk_rt_udivmod128",
            ["%r: i128 = urem %a, %b", "%s: i128 = sub %q, %r", "ret %s"],
        ),
        body(
            '".Lrt_div128_step"',
            ["%k: i128 = const 99", "%r: i128 = xor %q, %k", "ret %r"],
        ),
        body("plain", ["ret %q"]),
        func(
            "via",
            "%a: i128, %b: i128",
            "i128",
            [
                "%x: i128 = call @__funk_rt_sdiv128 %a, %b",
                "%y: i128 = call @__funk_rt_udivmod128 %a, %b",
                '%z: i128 = call @".Lrt_div128_step" %a, %b',
                "%s: i128 = add %x, %y",
                "%t: i128 = add %s, %z",
                "ret %t",
            ],
        ),
    ]
    var exe = build("i128-div-names", module(funcs))
    var pairs: List[Tuple[Int128, Int128]] = [
        (Int128(100), Int128(7)),
        (-(Int128(1) << 100), (Int128(1) << 64) + 1),
        (~(Int128(1) << 127), Int128(-3)),
    ]
    for p in pairs:
        var a = p[0]
        var b = p[1]
        var q = tdiv(a, b)
        var ur = signed(unsigned(a) % unsigned(b))
        var one = q + 1
        var two = q - ur
        var three = q ^ 99
        var sa = String(a)
        var sb = String(b)
        expect(exe, ["@__funk_rt_sdiv128", sa, sb], [String(one)])
        expect(exe, ["@__funk_rt_udivmod128", sa, sb], [String(two)])
        expect(exe, ['@".Lrt_div128_step"', sa, sb], [String(three)])
        expect(exe, ["@plain", sa, sb], [String(q)])
        expect(exe, ["@via", sa, sb], [String(one + two + three)])


def start(urem: UInt128) -> String:
    """A program that calls `@qa` and `@qb` from two object files that each
    carry the helper, and exits with 0 when both results are right."""
    var lo = (urem & UInt128(UInt64.max)).cast[DType.uint64]()
    var hi = (urem >> 64).cast[DType.uint64]()
    return String(
        "\t.text\n\t.globl\t_start\n_start:\n",
        (
            "\tmovq\t$-100, %rdi\n\tmovq\t$-1, %rsi\n\tmovl\t$7,"
            " %edx\n\txorl\t%ecx,"
        ),
        " %ecx\n",
        (
            "\tcall\tqa\n\tcmpq\t$-14, %rax\n\tjne\t1f\n\tcmpq\t$-1,"
            " %rdx\n\tjne\t1f\n"
        ),
        "\tmovl\t$5, %edi\n\tmovabsq\t$",
        UInt64(1) << 36,
        ", %rsi\n\tmovl\t$3, %edx\n\tmovl\t$1, %ecx\n",
        "\tcall\tqb\n\tmovabsq\t$",
        lo,
        ", %r8\n\tcmpq\t%r8, %rax\n\tjne\t1f\n",
        "\tmovabsq\t$",
        hi,
        ", %r8\n\tcmpq\t%r8, %rdx\n\tjne\t1f\n",
        "\txorl\t%edi, %edi\n\tmovl\t$231, %eax\n\tsyscall\n",
        "1:\tmovl\t$1, %edi\n\tmovl\t$231, %eax\n\tsyscall\n",
        '\t.section\t.note.GNU-stack,"",@progbits\n',
    )


def test_two_object_files_with_the_helper_link_into_one_program() raises:
    """Each object file holds the helper under local symbols, so a program
    links both with `ld` and no runtime of its own, and each function calls
    its own copy
    (`docs/decisions/x86-64-backend-lowering.md#division-at-i128`)."""
    var qa = func(
        "qa",
        "%a: i128, %b: i128",
        "i128",
        ["%r: i128 = sdiv %a, %b", "ret %r"],
        exported=True,
    )
    var qb = func(
        "qb",
        "%a: i128, %b: i128",
        "i128",
        ["%r: i128 = urem %a, %b", "ret %r"],
        exported=True,
    )
    var a = build("i128-div-link-a", module([qa]))
    var b = build("i128-div-link-b", module([qb]))
    var d = dir("i128-div-link")
    var source = String(d, "/s.s")
    var object = String(d, "/s.o")
    var program = String(d, "/s")
    var urem = ((UInt128(1) << 100) + 5) % ((UInt128(1) << 64) + 3)
    write_file(source, start(urem))
    var assembled = run_sh('exec as --64 -o "$@"', [object, source])
    assert_true(
        assembled.status == 0 and assembled.stderr == "", assembled.stderr
    )
    var linked = run_sh(
        'exec ld -m elf_x86_64 -static -o "$@"',
        [program, object, String(a, ".o"), String(b, ".o")],
    )
    assert_true(linked.status == 0 and linked.stderr == "", linked.stderr)
    var ran = run(program, [])
    assert_equal(ran.status, 0)


def test_division_is_lowered_at_every_width_of_the_backend() raises:
    """The backend divides at each width it lowers, `i128` included, and
    reports a division at any other width only by the width of its
    values."""
    var funcs = List[String]()
    for w in [1, 8, 16, 32, 64, 128]:
        for op in ["sdiv", "udiv exact", "srem", "urem"]:
            var name = String(op.replace(" ", "_"), w)
            var line = String("%r: i", w, " = ", op, " %a, %b")
            var params = String("%a: i", w, ", %b: i", w)
            funcs.append(func(name, params, String("i", w), [line, "ret %r"]))
    _ = build("i128-div-widths", module(funcs))
    for w in [7, 33, 65, 127, 129, 256]:
        var line = String("%r: i", w, " = sdiv %a, %b")
        var params = String("%a: i", w, ", %b: i", w)
        var f = func("d", params, String("i", w), [line, "ret %r"])
        var built = try_build(
            String("i128-div-i", w), module([f]), List[String]()
        )
        ref ran = built[0]
        assert_equal(ran.status, 1)
        var err = ran.stderr
        var no = String(
            "the x86-64 backend lowers i1, i8, i16, i32, i64, i128, f32, f64",
            " and pointers, not i",
            w,
        )
        assert_equal(err.count(no), 3, err)
        assert_equal(len(err.splitlines()), 3, err)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
