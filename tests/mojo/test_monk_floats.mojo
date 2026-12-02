"""`f32` and `f64` run natively (pmatos/funk#229): float constants, `fcmp` with each
of its fourteen predicates, and floats passed to and returned from
functions in SSE registers
(`docs/decisions/x86-64-backend-abi.md#floats-in-sse-registers`): the port
of funk's `crates/funk/tests/floats.rs`. A float constant is a float
literal, and a built executable reads and writes a float as its bits read
as a signed integer (ADR-2026-11-11-1438). Each comparison is checked
against the host's own IEEE 754 comparison, on zeros of both signs,
subnormals, ones, the largest finite values, infinities and NaNs, quiet
and signalling, with payloads and either sign.
"""

from std.testing import TestSuite

from monk_ir.dialects.core.compare import float_predicates

from monk_common import F32, F64, build, expect, func, module
from monk_common_b import as_i32, as_i64, f32_of, f64_of


def holds(p: String, c: Optional[Int]) raises -> Bool:
    """Whether the float predicate `p` holds of two values that compare
    as `c`, -1, 0 or 1, and nothing when they are unordered (`FPred.holds`
    in `lean/Koan/Core/FloatCompare.lean`)."""
    if p == "ord":
        return Bool(c)
    if p == "uno":
        return not c
    guard case .Some(o) = c else:
        return p.startswith("u")
    var rest = String(p[byte=1:])
    if rest == "eq":
        return o == 0
    if rest == "ne":
        return o != 0
    if rest == "lt":
        return o == -1
    if rest == "le":
        return o != 1
    if rest == "gt":
        return o == 1
    if rest == "ge":
        return o != -1
    raise Error("no predicate ", p)


def partial_cmp(a: Float64, b: Float64) -> Optional[Int]:
    """How `a` compares with `b`, as Rust's `partial_cmp` gives it."""
    if a < b:
        return -1
    if a == b:
        return 0
    if a > b:
        return 1
    return None


def fcmps(t: String) -> String:
    """The module of `@cmp(%a: T, %b: T)`, which gives each predicate's
    `fcmp` of `%a` and `%b`, in the order of `float_predicates`."""
    var body = List[String]()
    var names = List[String]()
    var results = List[String]()
    for p in float_predicates():
        body.append(String("%", p, ": i1 = fcmp ", p, " %a, %b"))
        names.append(String("%", p))
        results.append("i1")
    body.append(String("ret ", String(", ").join(names)))
    var params = String("%a: ", t, ", %b: ", t)
    return module([func("cmp", params, String(", ").join(results), body)])


def check(exe: String, a: String, b: String, c: Optional[Int]) raises:
    """Runs `@cmp` on `a` and `b`, which compare as `c`, and checks each
    predicate's result."""
    var want = List[String]()
    for p in float_predicates():
        want.append("true" if holds(p, c) else "false")
    expect(exe, ["@cmp", a, b], want)


def test_every_predicate_runs_at_f32_on_the_hard_values() raises:
    var exe = build("fcmp-f32", fcmps("f32"))
    for a in F32():
        for b in F32():
            var x = Float64(f32_of(UInt64(a)))
            var y = Float64(f32_of(UInt64(b)))
            var sa = String(as_i32(UInt64(a)))
            check(exe, sa, String(as_i32(UInt64(b))), partial_cmp(x, y))


def test_every_predicate_runs_at_f64_on_the_hard_values() raises:
    var exe = build("fcmp-f64", fcmps("f64"))
    for a in F64():
        for b in F64():
            var c = partial_cmp(f64_of(a), f64_of(b))
            check(exe, String(as_i64(a)), String(as_i64(b)), c)


def bits(k: Int) -> String:
    """The bits of argument `k` of `@f`: an `f64`, an `i64` or an
    `f32`, by `k`'s remainder by 3."""
    if k % 3 == 0:
        return String(Int64(0x4000_0000_0000_0000) + Int64(k))
    if k % 3 == 1:
        return String(-Int64(k))
    return String(Int32(0x3F80_0000) + Int32(k))


def test_floats_pass_and_return_in_sse_registers_and_on_the_stack() raises:
    """Floats pass in `%xmm0` to `%xmm7` apart from the integers, then on
    the stack, and come back in `%xmm0` and `%xmm1`, or in the result
    area: each argument comes back as its bits, at every position."""
    var kinds: List[String] = ["f64", "i64", "f32"]
    var ps = List[String]()
    var xs = List[String]()
    for k in range(18):
        ps.append(String("%x", k, ": ", kinds[k % 3]))
        xs.append(String("%x", k))
    var params = String(", ").join(ps)
    var callee = func("g", params, "f32, f64, i64", ["ret %x17, %x15, %x16"])
    var call = String(
        "%a: f32, %b: f64, %c: i64 = call @g ", String(", ").join(xs)
    )
    var caller = func("f", params, "f64, f32", [call, "ret %b, %a"])
    var two = func("two", "%x: f32, %y: f64", "f64, f32", ["ret %y, %x"])
    var exe = build("float-abi", module([callee, caller, two]))
    var args = List[String]()
    for k in range(18):
        args.append(bits(k))
    var all: List[String] = ["@f"]
    all.extend(args.copy())
    expect(exe, all, [args[15], args[17]])
    expect(exe, ["@two", "-4194304", "-1"], ["-1", "-4194304"])


def test_float_constants_give_their_bits() raises:
    """A constant gives its bits, each NaN's payload and sign included, and
    a comparison of a NaN constant with itself is unordered."""
    var k = func(
        "k",
        "",
        "f32, f64, f32, i1, i1",
        [
            "%a: f32 = const 0xffc00001",
            "%b: f64 = const 0x7ff8000000000001",
            "%c: f32 = const -0.0",
            "%e: i1 = fcmp oeq %a, %a",
            "%u: i1 = fcmp uno %c, %c",
            "ret %a, %b, %c, %e, %u",
        ],
    )
    var exe = build("float-const", module([k]))
    expect(
        exe,
        ["@k"],
        [
            "-4194303",
            "9221120237041090561",
            "-2147483648",
            "false",
            "false",
        ],
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
