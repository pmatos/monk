"""`bitcast` runs natively between `f32` and `i32` and between `f64` and
`i64` (pmatos/funk#241, `docs/decisions/x86-64-backend-lowering-floats.md#bit-casts`):
the port of funk's `crates/funk/tests/float_bitcast.rs`. A bit cast keeps
every bit, so each result is its operand's bits, a NaN's too, on the hard
values that `floats.rs` uses: zeros of both signs, subnormals, ones, the
largest finite values, infinities and NaNs, quiet and signalling, with
payloads and either sign. The floats pass and return in SSE registers and
the integers in general registers, so the cases also check that a bit cast
moves its value from one to the other.
"""

from std.testing import TestSuite

from monk_common import F32, F64, build, expect, func, module
from monk_common_b import as_i64


def bitcasts(t: String, i: String, sign: String) -> String:
    """The module of the bit casts at the float type `t` and the integer
    type `i`: `@bits` and `@float` cast each way, `@both` casts there
    and back, and `@flip` flips the sign bit of a float's bits with
    `xor`."""
    return module(
        [
            func(
                "bits",
                String("%a: ", t),
                i,
                [String("%r: ", i, " = bitcast %a"), "ret %r"],
            ),
            func(
                "float",
                String("%a: ", i),
                t,
                [String("%r: ", t, " = bitcast %a"), "ret %r"],
            ),
            func(
                "both",
                String("%a: ", t),
                t,
                [
                    String("%b: ", i, " = bitcast %a"),
                    String("%r: ", t, " = bitcast %b"),
                    "ret %r",
                ],
            ),
            func(
                "flip",
                String("%a: ", t),
                i,
                [
                    String("%s: ", i, " = const ", sign),
                    String("%b: ", i, " = bitcast %a"),
                    String("%r: ", i, " = xor %b, %s"),
                    "ret %r",
                ],
            ),
        ]
    )


def signed(w: Int, b: UInt64) -> String:
    """The low `w` bits of `b`, read as a signed integer."""
    var s = UInt64(64 - w)
    return String(as_i64(b << s) >> Int64(s))


def check(t: String, w: Int, bits: List[UInt64]) raises:
    """Builds the bit casts at the float type `t`, of `w` bits, and checks
    each of `bits` through them."""
    var sign = UInt64(1) << UInt64(w - 1)
    var exe = build(
        String("bitcast-", t),
        bitcasts(t, String("i", w), signed(w, sign)),
    )
    for b in bits:
        var x = signed(w, b)
        expect(exe, ["@bits", x], [x])
        expect(exe, ["@float", x], [x])
        expect(exe, ["@both", x], [x])
        expect(exe, ["@flip", x], [signed(w, b ^ sign)])


def test_bitcast_keeps_every_bit_at_f32() raises:
    var bits = List[UInt64]()
    for b in F32():
        bits.append(UInt64(b))
    check("f32", 32, bits)


def test_bitcast_keeps_every_bit_at_f64() raises:
    check("f64", 64, F64())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
