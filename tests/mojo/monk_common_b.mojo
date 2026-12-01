"""More helpers for the tests of the `monk` executable, beside
`monk_common`: the arithmetic of Rust that the ported tests lean on and that
Mojo spells otherwise. Mojo's `//` and `%` floor where Rust's truncate,
its float `%` is not C's `fmod`, and its `Int128` wraps where Rust's
checked arithmetic says that a result does not fit.
"""

from std.math import copysign, remainder
from std.memory import bitcast


def spell_bool(b: Bool) -> String:
    """`b` as Rust writes it: `true` or `false`."""
    return "true" if b else "false"


def f32_of(b: UInt64) -> Float32:
    """The `f32` whose bits are the low 32 bits of `b`."""
    return bitcast[DType.float32](UInt32(b & 0xFFFF_FFFF))


def f64_of(b: UInt64) -> Float64:
    """The `f64` whose bits are `b`."""
    return bitcast[DType.float64](b)


def bits32(x: Float32) -> UInt64:
    """The bits of `x`."""
    return UInt64(bitcast[DType.uint32](x))


def bits64(x: Float64) -> UInt64:
    """The bits of `x`."""
    return bitcast[DType.uint64](x)


def is_nan32(b: UInt64) -> Bool:
    """Whether the low 32 bits of `b` are a NaN of `f32`."""
    return (b & 0x7FFF_FFFF) > 0x7F80_0000


def is_nan64(b: UInt64) -> Bool:
    """Whether `b` are the bits of a NaN of `f64`."""
    return (b & 0x7FFF_FFFF_FFFF_FFFF) > 0x7FF0_0000_0000_0000


def c_fmod(x: Float64, y: Float64) -> Float64:
    """C's `fmod`, which is Rust's `%`: `x - n * y` with `n` the
    quotient truncated, exactly. IEEE 754's remainder differs from it by
    `y` where its sign is not `x`'s, and the sum is exact since its
    exact value, `fmod`'s, is a float."""
    var r = remainder(x, y)
    if r == 0:
        return copysign(Float64(0), x)
    if (r < 0) != (x < 0):
        return r + copysign(abs(y), x)
    return r


def pow2(k: Int) -> Float64:
    """`2^k`, exactly, for `k` from -1022 to 1023: Rust's
    `2f64.powi(k)`."""
    return f64_of(UInt64(k + 1023) << 52)


def as_i32(b: UInt64) -> Int64:
    """The low 32 bits of `b` read as an `i32`: Rust's `b as u32 as i32`."""
    return Int64(bitcast[DType.int32](UInt32(b & 0xFFFF_FFFF)))


def as_i64(b: UInt64) -> Int64:
    """`b` read as an `i64`: Rust's `b as i64`."""
    return bitcast[DType.int64](b)


def low64(x: Int128) -> Int128:
    """The low 64 bits of `x` read as signed: Rust's `x as i64`."""
    return Int128(
        bitcast[DType.int64](
            UInt64(x.cast[DType.uint128]() & 0xFFFF_FFFF_FFFF_FFFF)
        )
    )


def unsigned(x: Int128) -> UInt128:
    """The bits of `x` read as unsigned: Rust's `x as u128`."""
    return x.cast[DType.uint128]()


def signed(x: UInt128) -> Int128:
    """The bits of `x` read as signed: Rust's `x as i128`."""
    return x.cast[DType.int128]()


def tdiv(a: Int128, b: Int128) -> Int128:
    """Rust's `a / b`, which truncates toward zero. `b` is not 0, and not
    -1 where `a` is the minimum."""
    var q = a // b
    if a % b != 0 and (a < 0) != (b < 0):
        q += 1
    return q


def trem(a: Int128, b: Int128) -> Int128:
    """Rust's `a % b`, which takes the dividend's sign. `b` is not 0, and
    not -1 where `a` is the minimum."""
    var r = a % b
    if r != 0 and (r < 0) != (a < 0):
        r -= b
    return r


def checked_add(a: Int128, b: Int128) -> Optional[Int128]:
    """`a + b`, or nothing if it does not fit an `i128`."""
    var r = a + b
    if (a >= 0) == (b >= 0) and (r >= 0) != (a >= 0):
        return None
    return r


def checked_sub(a: Int128, b: Int128) -> Optional[Int128]:
    """`a - b`, or nothing if it does not fit an `i128`."""
    var r = a - b
    if (a >= 0) != (b >= 0) and (r >= 0) != (a >= 0):
        return None
    return r


def checked_mul(a: Int128, b: Int128) -> Optional[Int128]:
    """`a * b`, or nothing if it does not fit an `i128`."""
    var min = Int128(1) << 127
    if (a == -1 and b == min) or (b == -1 and a == min):
        return None
    var r = a * b
    if a != 0 and r // a != b:
        return None
    return r


def checked_div(a: Int128, b: Int128) -> Optional[Int128]:
    """Rust's `a.checked_div(b)`: nothing for a zero divisor or the minimum
    by -1."""
    if b == 0 or (a == Int128(1) << 127 and b == -1):
        return None
    return tdiv(a, b)


def checked_rem(a: Int128, b: Int128) -> Optional[Int128]:
    """Rust's `a.checked_rem(b)`: nothing for a zero divisor or the
    minimum by -1."""
    if b == 0 or (a == Int128(1) << 127 and b == -1):
        return None
    return trem(a, b)


def uchecked_add(a: UInt128, b: UInt128) -> Optional[UInt128]:
    """`a + b`, or nothing if it does not fit a `u128`."""
    var r = a + b
    if r < a:
        return None
    return r


def uchecked_sub(a: UInt128, b: UInt128) -> Optional[UInt128]:
    """`a - b`, or nothing if it is below zero."""
    if a < b:
        return None
    return a - b


def uchecked_mul(a: UInt128, b: UInt128) -> Optional[UInt128]:
    """`a * b`, or nothing if it does not fit a `u128`."""
    var r = a * b
    if a != 0 and r // a != b:
        return None
    return r


def opt(x: Optional[Int128]) -> String:
    """`x` as Rust's `{:?}` writes it: `Some(3)` or `None`."""
    if case .Some(v) = x:
        return String("Some(", v, ")")
    return "None"


def hex_list(xs: List[UInt64]) -> String:
    """`xs` in hexadecimal, as Rust's `{:x?}` writes a list."""
    var parts = List[String]()
    for x in xs:
        var h = hex(x)
        parts.append(String(h[byte=2:]))
    return String("[", String(", ").join(parts), "]")
