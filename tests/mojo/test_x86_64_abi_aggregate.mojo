"""The System V classes of aggregates (`abi.aggregate`). Each case that C
can write is pinned to what gcc 16 gives the C structure in its comment, at
`-O1` on x86-64 Linux: the registers it passes the structure in as an
argument, or returns it in. The cases that only koan can write, `i24`
elements, a float format that C lacks and a `long double` that shares its
eightbyte, follow the module's rules."""

from std.testing import TestSuite, assert_true

from monk_ir.dialects.core.types import float_type, int_type, ptr_type
from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Type
from monk_ir.ir.layout import LITTLE, MemLayout
from monk_ir.registry.spec import MemEntries
from monk_x86_64.abi.aggregate import Classes, Word, classify, merge


def i(w: UInt32) -> Type:
    """`iW`."""
    return int_type(w)


def f(e: UInt32, m: UInt32) -> Type:
    """`float(e, m)`."""
    return float_type(e, m)


def one(var a: Aggregate, t: Type, at: UInt64) -> Aggregate:
    """`a` with a field of one `t` at `at`."""
    return a^.field(at, t.copy(), None)


def rep(var a: Aggregate, t: Type, at: UInt64, n: UInt64) -> Aggregate:
    """`a` with a repeated field of `n` elements of `t` at `at`."""
    return a^.field(at, t.copy(), n)


def entries() -> MemEntries:
    """The default data layout: memory 0 of bytes and 64-bit pointers."""
    return MemEntries([MemLayout.default()])


def words(ws: List[Word]) -> Classes:
    """Classes that pass in registers."""
    return Classes(False, ws.copy())


def arg(a: Aggregate, want: Classes) raises:
    """Fails unless `a` as an argument has the classes `want`."""
    var got = classify(a, entries(), False)
    assert_true(got == want, String(a.name, ": ", got, ", not ", want))


def ret(a: Aggregate, want: Classes) raises:
    """Fails unless `a` as a result has the classes `want`."""
    var got = classify(a, entries(), True)
    assert_true(got == want, String(a.name, ": ", got, ", not ", want))


def test_a_float_and_an_int_share_one_integer_eightbyte() raises:
    """`struct { float f; int i; }` passes in `%rdi`."""
    var a = one(one(Aggregate("fi", 0, 8, 4), f(8, 23), 0), i(32), 4)
    arg(a, words([Word.Integer]))
    ret(a, words([Word.Integer]))


def test_mixed_eightbytes_take_one_register_of_each_kind() raises:
    """`struct { double d; long l; }` passes in `%xmm0` and `%rdi`, and
    comes back in `%xmm0` and `%rax`."""
    var a = one(one(Aggregate("dl", 0, 16, 8), f(11, 52), 0), i(64), 8)
    arg(a, words([Word.Sse, Word.Integer]))
    ret(a, words([Word.Sse, Word.Integer]))
    var b = one(one(Aggregate("ld", 0, 16, 8), ptr_type(0), 0), f(11, 52), 8)
    arg(b, words([Word.Integer, Word.Sse]))


def test_more_than_two_eightbytes_pass_in_memory() raises:
    """`struct { long a, b, c; }` is copied onto the stack."""
    var a = rep(Aggregate("three", 0, 24, 8), i(64), 0, 3)
    arg(a, Classes.in_memory())
    ret(a, Classes.in_memory())
    var big = rep(Aggregate("floats", 0, 20, 4), f(8, 23), 0, 5)
    arg(big, Classes.in_memory())


def test_floats_fill_sse_eightbytes() raises:
    """`struct { float a, b, c; }` passes in `%xmm0` and `%xmm1`; a
    `_Float16 h[4]` beside an `int` in `%xmm0` and `%edi`."""
    var a = rep(Aggregate("f3", 0, 12, 4), f(8, 23), 0, 3)
    arg(a, words([Word.Sse, Word.Sse]))
    var h = one(rep(Aggregate("h4", 0, 12, 4), f(5, 10), 0, 4), i(32), 8)
    arg(h, words([Word.Sse, Word.Integer]))
    var bf = rep(Aggregate("bf", 0, 4, 2), f(8, 7), 0, 2)
    arg(bf, words([Word.Sse]))


def test_a_float128_takes_one_whole_sse_register() raises:
    """`struct { __float128 q; }` passes and comes back in `%xmm0`."""
    var a = one(Aggregate("q", 0, 16, 16), f(15, 112), 0)
    arg(a, words([Word.Sse, Word.SseUp]))
    ret(a, words([Word.Sse, Word.SseUp]))


def test_a_long_double_passes_in_memory_and_returns_in_st0() raises:
    """`struct { long double x; }` is copied onto the stack, and comes
    back in `%st0`."""
    var a = one(Aggregate("x87", 0, 16, 16), f(15, 64), 0)
    arg(a, Classes.in_memory())
    ret(a, words([Word.X87, Word.X87Up]))
    var shared = one(one(Aggregate("x87i", 0, 16, 16), f(15, 64), 0), i(16), 10)
    ret(shared, Classes.in_memory())


def test_an_eightbyte_with_no_field_is_passed_in_no_register() raises:
    """`struct { _Alignas(16) long a; }` passes in `%rdi` alone."""
    var a = one(Aggregate("pad", 0, 16, 16), i(64), 0)
    arg(a, words([Word.Integer, Word.NoClass]))


def test_bytes_and_odd_integers_are_integer() raises:
    """`struct { char c[12]; }` passes in `%rdi` and `%esi`; an `i128`
    field in two registers, as `__int128` does; koan's `i24` elements and
    a float format that C lacks are integers."""
    arg(
        rep(Aggregate("c12", 0, 12, 1), i(8), 0, 12),
        words([Word.Integer, Word.Integer]),
    )
    arg(
        one(Aggregate("w", 0, 16, 16), i(128), 0),
        words([Word.Integer, Word.Integer]),
    )
    arg(
        rep(Aggregate("i24s", 0, 16, 4), i(24), 0, 4),
        words([Word.Integer, Word.Integer]),
    )
    arg(rep(Aggregate("fp8", 0, 2, 1), f(4, 3), 0, 2), words([Word.Integer]))


def test_an_integer_in_an_eightbyte_of_floats_makes_it_integer() raises:
    """`struct { float a; short s; float b; }`: the first eightbyte holds
    a float and a short, so it is INTEGER; the second is SSE."""
    var a = one(
        one(one(Aggregate("fsf", 0, 12, 4), f(8, 23), 0), i(16), 4), f(8, 23), 8
    )
    arg(a, words([Word.Integer, Word.Sse]))


def test_an_empty_layout_passes_nothing() raises:
    """A structure of size 0, a GNU C extension, takes no register, nor
    does a repeated field of no elements add a class."""
    arg(Aggregate("empty", 0, 0, 1), words(List[Word]()))
    var a = rep(one(Aggregate("flex", 0, 4, 4), i(32), 0), i(8), 4, 0)
    arg(a, words([Word.Integer]))


def test_results_come_back_by_the_same_classes() raises:
    """`struct { __int128 w; }` comes back in `%rax` and `%rdx`, and
    `struct { void *p; double d; }` in `%rax` and `%xmm0`."""
    ret(
        one(Aggregate("w", 0, 16, 16), i(128), 0),
        words([Word.Integer, Word.Integer]),
    )
    var pd = one(one(Aggregate("pd", 0, 16, 8), ptr_type(0), 0), f(11, 52), 8)
    ret(pd, words([Word.Integer, Word.Sse]))
    ret(Aggregate("empty", 0, 0, 1), words(List[Word]()))


def test_a_layout_of_other_units_is_not_classified() raises:
    """A layout in a memory of 16-bit units has no bytes to classify."""
    var e = MemEntries(
        [MemLayout.default(), MemLayout(1, 16, 64, LITTLE, None, False)]
    )
    var a = one(Aggregate("w16", 1, 2, 1), i(16), 0)
    var why = String()
    try:
        _ = classify(a, e, False)
    except err:
        why = String(err)
    assert_true("16-bit units" in why, String("not refused by unit: ", why))


def test_the_merge_rules_follow_the_psabi_order() raises:
    assert_true(merge(Word.NoClass, Word.Sse) == Word.Sse)
    assert_true(merge(Word.Sse, Word.Integer) == Word.Integer)
    assert_true(merge(Word.X87Up, Word.Integer) == Word.Integer)
    assert_true(merge(Word.X87, Word.Sse) == Word.Memory)
    assert_true(merge(Word.Memory, Word.Integer) == Word.Memory)
    assert_true(merge(Word.Sse, Word.Sse) == Word.Sse)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
