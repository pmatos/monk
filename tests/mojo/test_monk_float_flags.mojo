"""The fast-math flags build and run natively at `f32` and `f64` (pmatos/funk#242,
`docs/decisions/x86-64-backend-lowering-floats.md#fast-math-flags`): the
port of funk's `crates/funk/tests/float_flags.rs`. The backend ignores
`nnan`, `ninf` and `nsz`: an op without a flag refines the op with it
(`Koan.Core.FloatFlagLaws`), so each flagged op gives what the op without
flags gives, which this test checks on operands that break no flag, and
gives some value where the flagged op gives poison.
"""

from std.math import fma, sqrt
from std.testing import TestSuite, assert_equal, assert_true

from monk_common import build, expect, func, json_values, module, run
from monk_common_b import (
    as_i32,
    as_i64,
    bits32,
    bits64,
    c_fmod,
    f64_of,
    spell_bool,
)


def ops(t: String, flags: String) -> String:
    """`@f(%a: T, %b: T)`, which applies each float op with `flags` to `%a`
    and `%b`, the remainders among them, and returns every result, `fcmp
    olt` last."""
    var f = String()
    if flags != "":
        f = String(" ", flags)
    var body: List[String] = [
        String("%s: ", t, " = fadd", f, " round(rne) %a, %b"),
        String("%d: ", t, " = fsub", f, " round(rne) %a, %b"),
        String("%m: ", t, " = fmul", f, " round(rne) %a, %b"),
        String("%q: ", t, " = fdiv", f, " round(rne) %a, %b"),
        String("%n: ", t, " = fneg", f, " %a"),
        String("%v: ", t, " = fabs", f, " %n"),
        String("%r: ", t, " = sqrt", f, " round(rne) %b"),
        String("%x: ", t, " = fma", f, " round(rne) %a, %b, %a"),
        String("%e: ", t, " = frem", f, " %a, %b"),
        String("%o: ", t, " = fmod", f, " %a, %b"),
        String("%c: i1 = fcmp", f, " olt %a, %b"),
        "ret %s, %d, %m, %q, %n, %v, %r, %x, %e, %o, %c",
    ]
    var ts = List[String]()
    for _ in range(10):
        ts.append(t)
    ts.append("i1")
    var params = String("%a: ", t, ", %b: ", t)
    return module([func("f", params, String(", ").join(ts), body)])


def bits(t: String, x: Float64) -> String:
    """The bits of `x` at `t`, as a signed integer, as the entry reads and
    writes a float."""
    if t == "f32":
        return String(as_i32(bits32(Float32(x))))
    return String(as_i64(bits64(x)))


def want(t: String, a: Float64, b: Float64) -> List[String]:
    """What `@f` gives on `a` and `b` without flags, by the host's
    arithmetic."""
    var fused: Float64
    if t == "f32":
        fused = Float64(fma(Float32(a), Float32(b), Float32(a)))
    else:
        fused = fma(a, b, a)
    # IEEE 754's remainder and C's `fmod`, exact on these operands.
    var frem = a - round(a / b) * b
    var v = List[String]()
    for x in [
        a + b,
        a - b,
        a * b,
        a / b,
        -a,
        abs(a),
        sqrt(b),
        fused,
        frem,
        c_fmod(a, b),
    ]:
        v.append(bits(t, x))
    v.append(spell_bool(a < b))
    return v^


def test_flagged_ops_give_the_results_of_ops_without_flags() raises:
    for t in ["f32", "f64"]:
        for flags in ["", "nnan", "ninf", "nsz", "nnan ninf nsz"]:
            var name = String("flags-", t, "-", flags.replace(" ", "-"))
            var exe = build(name, ops(t, flags))
            var pairs: List[Tuple[Float64, Float64]] = [
                (1.5, 2.0),
                (-3.25, 0.5),
                (6.0, 4.0),
            ]
            for p in pairs:
                var a = p[0]
                var b = p[1]
                expect(exe, ["@f", bits(t, a), bits(t, b)], want(t, a, b))


def test_flagged_ops_run_where_their_result_is_poison() raises:
    """Where a flag makes the result poison, native code gives some value,
    which refines it: the run ends normally, with a value for each result
    and nothing on stderr."""
    var nan = f64_of(0x7FF8_0000_0000_0000)
    var inf = f64_of(0x7FF0_0000_0000_0000)
    for t in ["f32", "f64"]:
        var exe = build(String("flags-poison-", t), ops(t, "nnan ninf"))
        var pairs: List[Tuple[Float64, Float64]] = [
            (nan, 1.0),
            (inf, 2.0),
            (0.0, 0.0),
        ]
        for p in pairs:
            var a = p[0]
            var b = p[1]
            var ran = run(exe, ["@f", bits(t, a), bits(t, b)])
            var why = String(
                t, " ", a, " ", b, ": ", ran.status, " ", ran.stdout, ran.stderr
            )
            assert_true(ran.status == 0, why)
            assert_true(ran.stderr == "", why)
            assert_equal(
                len(json_values(ran.stdout)), 11, String(t, " ", a, " ", b)
            )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
