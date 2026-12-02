"""Every op that the backend lowers at `i128` (pmatos/funk#21), run natively on values
that cross the 64-bit boundary and on the boundary bit patterns, and
checked against Rust's `i128` and `u128` arithmetic: the port of funk's
`crates/funk/tests/i128_ops.rs`. Where the source gives poison, from a
broken flag or a shift by 128 or more, a test asks only for a value of the
type (ADR-2026-10-30-2248); everywhere else it asks for the exact result.
"""

from std.testing import TestSuite, assert_true

from monk_ir.dialects.core.arith import wrap_flag_sets

from monk_common import boundaries, build
from monk_common import check_i128 as check
from monk_common import expect, func, module, spell, wrap
from monk_common_b import (
    checked_add,
    checked_mul,
    checked_sub,
    signed,
    uchecked_add,
    uchecked_mul,
    uchecked_sub,
    unsigned,
)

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


def arith(
    op: String, flags: List[String], a: Int128, b: Int128
) raises -> Optional[Int128]:
    """`op` with `flags` on `a` and `b`: the wrapped result, or nothing
    when a flag is broken, so that the result is poison."""
    var ua = unsigned(a)
    var ub = unsigned(b)
    var fits_unsigned: Bool
    var fits_signed: Bool
    var wrapped: Int128
    if op == "add":
        fits_unsigned = Bool(uchecked_add(ua, ub))
        fits_signed = Bool(checked_add(a, b))
        wrapped = a + b
    elif op == "sub":
        fits_unsigned = Bool(uchecked_sub(ua, ub))
        fits_signed = Bool(checked_sub(a, b))
        wrapped = a - b
    elif op == "mul":
        fits_unsigned = Bool(uchecked_mul(ua, ub))
        fits_signed = Bool(checked_mul(a, b))
        wrapped = a * b
    else:
        raise Error("no op ", op)
    var broken = ("nuw" in flags and not fits_unsigned) or (
        "nsw" in flags and not fits_signed
    )
    if broken:
        return None
    return wrapped


def predicate(p: String, a: Int128, b: Int128) raises -> Bool:
    """What the predicate `p` of `icmp` computes."""
    if p == "eq":
        return a == b
    if p == "ne":
        return a != b
    if p == "slt":
        return a < b
    if p == "sle":
        return a <= b
    if p == "sgt":
        return a > b
    if p == "sge":
        return a >= b
    if p == "ult":
        return unsigned(a) < unsigned(b)
    if p == "ule":
        return unsigned(a) <= unsigned(b)
    if p == "ugt":
        return unsigned(a) > unsigned(b)
    if p == "uge":
        return unsigned(a) >= unsigned(b)
    raise Error("no predicate ", p)


def bitwise(op: String, a: Int128, b: Int128) raises -> Int128:
    """What the bitwise op `op` computes."""
    if op == "and":
        return a & b
    if op == "or":
        return a | b
    if op == "xor":
        return a ^ b
    raise Error("no op ", op)


def shift(op: String, a: Int128, n: Int128) raises -> Int128:
    """What the shift `op` computes for an amount below 128."""
    if op == "shl":
        return signed(unsigned(a) << unsigned(n))
    if op == "lshr":
        return signed(unsigned(a) >> unsigned(n))
    if op == "ashr":
        return a >> n
    raise Error("no op ", op)


def joined(op: String, flags: List[String], sep: String) -> String:
    var words: List[String] = [op]
    words.extend(flags.copy())
    return sep.join(words)


def test_add_sub_and_mul_carry_borrow_and_keep_the_high_half_of_products() raises:
    var ops: List[String] = ["add", "sub", "mul"]
    var funcs = List[String]()
    for op in ops:
        for fs in wrap_flag_sets():
            var line = String("%r: i128 = ", joined(op, fs, " "), " %a, %b")
            var name = joined(op, fs, "_")
            funcs.append(
                func(name, "%a: i128, %b: i128", "i128", [line, "ret %r"])
            )
    var exe = build("i128-arith", module(funcs))
    var poison = 0
    for a in materialize[VALUES]():
        for b in materialize[VALUES]():
            var sa = String(a)
            var sb = String(b)
            for op in ops:
                for fs in wrap_flag_sets():
                    var name = String("@", joined(op, fs, "_"))
                    var r = arith(op, fs, a, b)
                    if not r:
                        poison += 1
                    check(exe, [name, sa, sb], r)
    assert_true(poison > 0, "no value breaks a flag")


def test_bitwise_ops_and_comparisons_read_both_halves() raises:
    var preds: List[String] = [
        "eq",
        "ne",
        "slt",
        "sle",
        "sgt",
        "sge",
        "ult",
        "ule",
        "ugt",
        "uge",
    ]
    var ops: List[String] = ["and", "or", "xor"]
    var funcs = List[String]()
    for op in ops:
        var line = String("%r: i128 = ", op, " %a, %b")
        funcs.append(func(op, "%a: i128, %b: i128", "i128", [line, "ret %r"]))
    for p in preds:
        var line = String("%r: i1 = icmp ", p, " %a, %b")
        funcs.append(func(p, "%a: i128, %b: i128", "i1", [line, "ret %r"]))
    var exe = build("i128-bitwise-icmp", module(funcs))
    for a in materialize[VALUES]():
        for b in materialize[VALUES]():
            var sa = String(a)
            var sb = String(b)
            for op in ops:
                var want = String(bitwise(op, a, b))
                expect(exe, [String("@", op), sa, sb], [want])
            for p in preds:
                var want = "true" if predicate(p, a, b) else "false"
                expect(exe, [String("@", p), sa, sb], [want])


comptime AMOUNTS: List[Int128] = [
    0,
    1,
    63,
    64,
    65,
    127,
    128,
    129,
    255,
    256,
    Int128(1) << 64,
    (Int128(1) << 64) + 1,
    -1,
    Int128(1) << 127,
    ~(Int128(1) << 127),
]
"""Amounts below 64, at 64 and above, at 127, and of 128 or more, which
give poison, among them amounts whose low half is below 128."""


def test_shifts_cross_the_halves_and_give_poison_at_128_or_more() raises:
    var shifts: List[String] = ["shl", "lshr", "ashr"]
    var funcs = List[String]()
    for op in shifts:
        var line = String("%r: i128 = ", op, " %a, %n")
        funcs.append(func(op, "%a: i128, %n: i128", "i128", [line, "ret %r"]))
    var exe = build("i128-shift", module(funcs))
    for a in materialize[VALUES]():
        for n in materialize[AMOUNTS]():
            for op in shifts:
                var r = Optional[Int128]()
                if n >= 0 and n < 128:
                    r = shift(op, a, n)
                check(exe, [String("@", op), String(a), String(n)], r)


def test_select_chooses_both_halves() raises:
    var line = "%r: i128 = select %c, %a, %b"
    var f = func("sel", "%c: i1, %a: i128, %b: i128", "i128", [line, "ret %r"])
    var exe = build("i128-select", module([f]))
    for a in materialize[VALUES]():
        for b in materialize[VALUES]():
            var sa = String(a)
            var sb = String(b)
            expect(exe, ["@sel", "true", sa, sb], [sa])
            expect(exe, ["@sel", "false", sa, sb], [sb])


def test_width_changes_go_to_and_from_i128() raises:
    var narrow: List[UInt32] = [1, 8, 16, 32, 64]
    var funcs = List[String]()
    for m in narrow:
        var t = String("i", m)
        for op in ["zext", "sext"]:
            var line = String("%r: i128 = ", op, " %a")
            funcs.append(
                func(String(op, m), String("%a: ", t), "i128", [line, "ret %r"])
            )
        var line = String("%r: ", t, " = trunc %a")
        funcs.append(func(String("trunc", m), "%a: i128", t, [line, "ret %r"]))
    var exe = build("i128-width", module(funcs))
    for m in narrow:
        for v in boundaries(m):
            var zext = v % (Int128(1) << Int128(m))
            expect(exe, [String("@zext", m), spell(m, v)], [String(zext)])
            expect(exe, [String("@sext", m), spell(m, v)], [String(v)])
        for v in materialize[VALUES]():
            var name = String("@trunc", m)
            expect(exe, [name, String(v)], [spell(m, wrap(m, v))])


def test_freeze_keeps_both_halves_of_one_value() raises:
    """`%p` is `add nsw %a, 1`, poison on the maximum. A frozen value is one
    value, both halves of it: `xor %f, %f` and `sub %f, %f` give 0, and the
    high half that one use reads is the one that another reads."""
    var p: List[String] = [
        "%one: i128 = const 1",
        "%p: i128 = add nsw %a, %one",
        "%f: i128 = freeze %p",
    ]

    def body(name: String, ops: List[String]) {p} -> String:
        var lines = p.copy()
        lines.extend(ops.copy())
        return func(name, "%a: i128", "i128", lines)

    var funcs: List[String] = [
        body("keep", ["ret %f"]),
        body("xor", ["%d: i128 = xor %f, %f", "ret %d"]),
        body("sub", ["%d: i128 = sub %f, %f", "ret %d"]),
        body(
            "halves",
            [
                "%k: i128 = const 64",
                "%h: i128 = lshr %f, %k",
                "%g: i128 = shl %f, %k",
                "%l: i128 = lshr %g, %k",
                "%hi: i128 = shl %h, %k",
                "%w: i128 = or %hi, %l",
                "%d: i128 = xor %w, %f",
                "ret %d",
            ],
        ),
    ]
    var exe = build("i128-freeze", module(funcs))
    for a in materialize[VALUES]():
        var sa = String(a)
        check(exe, ["@keep", sa], checked_add(a, 1))
        for f in ["@xor", "@sub", "@halves"]:
            expect(exe, [f, sa], ["0"])


def test_constants_are_both_halves_of_their_value() raises:
    var funcs = List[String]()
    var vs = materialize[VALUES]()
    for k in range(len(vs)):
        var line = String("%c: i128 = const ", vs[k])
        funcs.append(func(String("c", k), "", "i128", [line, "ret %c"]))
    var exe = build("i128-const", module(funcs))
    for k in range(len(vs)):
        expect(exe, [String("@c", k)], [String(vs[k])])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
