"""The tests of funk's `abi/layout.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_x86_64.abi.abi import passed
from monk_x86_64.abi.layout import Layout, Loc, layout
from monk_x86_64.asm import Reg
from monk_x86_64.width import Class


def ints(words: List[Int]) -> List[Class]:
    """The classes of integer arguments of `words` eightbytes each."""
    var out = List[Class]()
    for w in words:
        out.append(Class.int(w))
    return out^


def rep(v: Int, n: Int) -> List[Int]:
    """`n` copies of `v`."""
    return List[Int](length=n, fill=v)


def regs(rs: List[Reg]) -> List[Loc]:
    """Each of `rs` as a place."""
    var out = List[Loc]()
    for r in rs:
        out.append(Loc.reg(r))
    return out^


def stack(ats: List[Int]) -> List[Loc]:
    """Each of `ats` as a place on the stack."""
    var out = List[Loc]()
    for a in ats:
        out.append(Loc.stack(a))
    return out^


def xmm(n: UInt8) -> List[Loc]:
    """`%xmmN` as the one place of an argument."""
    return [Loc.xmm(n)]


def same(got: List[Loc], want: List[Loc]) raises:
    """Fails the test unless the two lists of places are equal."""
    var shown = String()
    for l in got:
        shown += String(l, " ")
    assert_true(got == want, shown)


def test_six_eightbytes_go_in_registers_and_the_rest_on_the_stack() raises:
    assert_true(layout(ints([])) == Layout(List[List[Loc]](), 0))
    var l = layout(ints(rep(1, 8)))
    var want = List[List[Loc]]()
    for r in [Reg.Rdi, Reg.Rsi, Reg.Rdx, Reg.Rcx, Reg.R8, Reg.R9]:
        want.append(regs([r]))
    want.append(stack([0]))
    want.append(stack([8]))
    assert_true(l == Layout(want^, 16))
    assert_equal(layout(ints(rep(1, 7))).stack, 16)
    assert_equal(layout(ints(rep(1, 9))).stack, 32)


def test_an_i128_takes_two_registers_in_order() raises:
    """Three `i128`s fill the six registers in pairs, low half first."""
    var l = layout(ints([2, 2, 2]))
    same(l.args[0], regs([Reg.Rdi, Reg.Rsi]))
    same(l.args[1], regs([Reg.Rdx, Reg.Rcx]))
    same(l.args[2], regs([Reg.R8, Reg.R9]))
    assert_equal(len(l.args), 3)
    assert_equal(l.stack, 0)
    l = layout(ints([1, 2, 1]))
    assert_equal(len(l.args), 3)
    same(l.args[0], regs([Reg.Rdi]))
    same(l.args[1], regs([Reg.Rsi, Reg.Rdx]))
    same(l.args[2], regs([Reg.Rcx]))


def test_layouts_match_gcc_and_clang() raises:
    """The four layouts that gcc 16 and clang give these C prototypes, with
    `long` for one eightbyte and `__int128` for two."""
    # g1(long a, b, c, d, e, __int128 x, long y): one register is left
    # for x, so x goes on the stack whole, and y takes %r9.
    var l = layout(ints([1, 1, 1, 1, 1, 2, 1]))
    same(l.args[5], stack([0, 8]))
    same(l.args[6], regs([Reg.R9]))
    assert_equal(l.stack, 16)
    # g2(long a, b, c, d, e, f, s, __int128 x, long t): x is aligned to
    # 16, past a hole after s.
    l = layout(ints([1, 1, 1, 1, 1, 1, 1, 2, 1]))
    same(l.args[6], stack([0]))
    same(l.args[7], stack([16, 24]))
    same(l.args[8], stack([32]))
    assert_equal(l.stack, 48)
    # g3(__int128 a, b, c, d, long e): d goes on the stack, then e.
    l = layout(ints([2, 2, 2, 2, 1]))
    same(l.args[3], stack([0, 8]))
    same(l.args[4], stack([16]))
    assert_equal(l.stack, 32)
    # g4(long a, __int128 b, c, d): %r9 is left over, and d goes on the
    # stack.
    l = layout(ints([1, 2, 2, 2]))
    same(l.args[0], regs([Reg.Rdi]))
    same(l.args[1], regs([Reg.Rsi, Reg.Rdx]))
    same(l.args[2], regs([Reg.Rcx, Reg.R8]))
    same(l.args[3], stack([0, 8]))
    assert_equal(l.stack, 16)


def test_the_address_of_a_result_area_moves_the_arguments_along() raises:
    """The layouts that gcc 16 and clang give these C prototypes, whose
    structure result goes in memory, so its address takes `%rdi` first."""
    # s1 f(long a, b, c, d, __int128 x): x would have had %r8 and %r9;
    # with the address first, only %r9 is left, so x goes on the stack.
    same(layout(ints([1, 1, 1, 1, 2])).args[4], regs([Reg.R8, Reg.R9]))
    var l = layout(passed(1, ints([1, 1, 1, 1, 2])))
    same(l.args[0], regs([Reg.Rdi]))
    same(l.args[4], regs([Reg.R8]))
    same(l.args[5], stack([0, 8]))
    assert_equal(l.stack, 16)
    # s2 f(__int128 a, b, long c, __int128 d): the address, a and b
    # take five registers; c takes %r9, and d goes on the stack.
    l = layout(passed(1, ints([2, 2, 1, 2])))
    same(l.args[1], regs([Reg.Rsi, Reg.Rdx]))
    same(l.args[2], regs([Reg.Rcx, Reg.R8]))
    same(l.args[3], regs([Reg.R9]))
    same(l.args[4], stack([0, 8]))
    # s3 f(long a, b, c, d, e, __int128 x, long y): y has no register
    # left, and goes at 16, after x.
    l = layout(passed(1, ints([1, 1, 1, 1, 1, 2, 1])))
    same(l.args[5], regs([Reg.R9]))
    same(l.args[6], stack([0, 8]))
    same(l.args[7], stack([16]))
    assert_equal(l.stack, 32)
    assert_true(passed(0, ints([2, 1])) == ints([2, 1]))


def test_an_i128_on_the_stack_is_aligned_to_16_wherever_it_falls() raises:
    var l = layout(ints([2, 2, 2, 1, 2, 1, 2]))
    same(l.args[3], stack([0]))
    same(l.args[4], stack([16, 24]))
    same(l.args[5], stack([32]))
    same(l.args[6], stack([48, 56]))
    assert_equal(l.stack, 64)
    l = layout(ints([2, 2, 2, 2, 2]))
    same(l.args[4], stack([16, 24]))
    assert_equal(l.stack, 32)


def test_floats_take_the_sse_registers_apart_from_the_integers() raises:
    """The layouts that gcc and clang give these C prototypes, with
    `double` for a float argument: floats take `%xmm0` to `%xmm7` apart
    from the integers, and go on the stack in order after that."""
    comptime I = Class.Int
    comptime P = Class.Pair
    comptime F = Class.Sse
    # h1(long a, double x, long b, double y)
    var l = layout([I, F, I, F])
    assert_equal(len(l.args), 4)
    same(l.args[0], regs([Reg.Rdi]))
    same(l.args[1], xmm(0))
    same(l.args[2], regs([Reg.Rsi]))
    same(l.args[3], xmm(1))
    assert_equal(l.stack, 0)
    # h2(double x0..x8, long a): the ninth double goes on the stack.
    var cs = List[Class](length=9, fill=F)
    cs.append(I)
    l = layout(cs)
    same(l.args[7], xmm(7))
    same(l.args[8], stack([0]))
    same(l.args[9], regs([Reg.Rdi]))
    assert_equal(l.stack, 16)
    # h3(long a..f, double x, long g, __int128 z, double y): g and z go
    # on the stack, and x and y in registers.
    l = layout([I, I, I, I, I, I, F, I, P, F])
    same(l.args[6], xmm(0))
    same(l.args[7], stack([0]))
    same(l.args[8], stack([16, 24]))
    same(l.args[9], xmm(1))
    assert_equal(l.stack, 32)
    # h4(double x0..x7, double y, __int128 z): y on the stack, and z in
    # the first two integer registers.
    cs = List[Class](length=9, fill=F)
    cs.append(P)
    l = layout(cs)
    same(l.args[8], stack([0]))
    same(l.args[9], regs([Reg.Rdi, Reg.Rsi]))
    assert_equal(l.stack, 16)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
