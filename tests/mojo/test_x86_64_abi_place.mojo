"""Where aggregates pass by value (`abi.layout.place`) and come back
(`abi.returned`). Each case that C can write is pinned to where gcc 16, at
`-O1` on x86-64 Linux, passes or returns the C structure in its comment;
the NO_CLASS eightbyte, which only koan can write, follows the rules."""

from std.testing import TestSuite, assert_true

from monk_x86_64.abi.aggregate import Classes, Word
from monk_x86_64.abi.layout import ByValue, Loc, Placement, Shape, place
from monk_x86_64.abi.returned import Back, returned
from monk_x86_64.asm import Reg
from monk_x86_64.width import Class


def ints(n: Int) -> List[Shape]:
    """`n` arguments of one INTEGER eightbyte."""
    var shapes = List[Shape]()
    for _ in range(n):
        shapes.append(Shape.scalar(Class.Int))
    return shapes^


def floats(n: Int) -> List[Shape]:
    """`n` arguments of one SSE eightbyte."""
    var shapes = List[Shape]()
    for _ in range(n):
        shapes.append(Shape.scalar(Class.Sse))
    return shapes^


def agg(ws: List[Word], size: Int, align: Int) -> Shape:
    """An aggregate of the classes `ws` that passes in registers."""
    return Shape.aggregate(ByValue(Classes(False, ws.copy()), size, align))


def mem(size: Int, align: Int) -> Shape:
    """An aggregate that passes in memory."""
    return Shape.aggregate(ByValue(Classes.in_memory(), size, align))


def shown(locs: List[Optional[Loc]]) -> String:
    """The places of one argument, as a message shows them."""
    var s = String("[")
    for i in range(len(locs)):
        if i > 0:
            s += ", "
        if locs[i]:
            s += String(locs[i].value())
        else:
            s += "None"
    return s + "]"


def at(p: Placement, i: Int, want: List[Optional[Loc]]) raises:
    """Fails unless argument `i` passes at `want`."""
    assert_true(
        p.args[i] == want,
        String("argument ", i, ": ", shown(p.args[i]), ", not ", shown(want)),
    )


def area(p: Placement, stack: Int, align: Int) raises:
    """Fails unless the stack area takes `stack` bytes aligned to `align`."""
    assert_true(
        p.stack == stack and p.align == align,
        String("stack ", p.stack, " aligned ", p.align),
    )


def reg(r: Reg) -> Optional[Loc]:
    """In the register `r`."""
    return Loc.reg(r)


def xmm(n: UInt8) -> Optional[Loc]:
    """In `%xmmN`."""
    return Loc.xmm(n)


def stk(off: Int) -> Optional[Loc]:
    """On the stack at `off`."""
    return Loc.stack(off)


def test_a_large_structure_is_copied_onto_the_stack() raises:
    # long take_big(long x, struct { long a, b, c; } s)
    var shapes = ints(1)
    shapes.append(mem(24, 8))
    var p = place(shapes)
    at(p, 0, [reg(Reg.Rdi)])
    at(p, 1, [stk(0), stk(8), stk(16)])
    area(p, 32, 16)


def test_a_structure_on_the_stack_keeps_its_alignment() raises:
    # long s16(long a, ..., long g, struct { _Alignas(16) long a; long b, c; })
    var shapes = ints(7)
    shapes.append(mem(32, 16))
    var p = place(shapes)
    at(p, 6, [stk(0)])
    at(p, 7, [stk(16), stk(24), stk(32), stk(40)])
    area(p, 48, 16)


def test_an_alignment_over_16_aligns_the_stack_area() raises:
    # long s32(long a, ..., long g, struct { _Alignas(32) long a; })
    var shapes = ints(7)
    shapes.append(mem(32, 32))
    var p = place(shapes)
    at(p, 7, [stk(32), stk(40), stk(48), stk(56)])
    area(p, 64, 32)


def test_two_integer_eightbytes_take_two_registers() raises:
    # long f(struct { long a, b; } s, long h)
    var shapes = List[Shape]()
    shapes.append(agg([Word.Integer, Word.Integer], 16, 8))
    shapes.append(Shape.scalar(Class.Int))
    var p = place(shapes)
    at(p, 0, [reg(Reg.Rdi), reg(Reg.Rsi)])
    at(p, 1, [reg(Reg.Rdx)])
    area(p, 0, 16)


def test_with_no_registers_left_a_structure_goes_on_the_stack() raises:
    # long s8(long a, ..., long g, struct { long a, b; } s, long h)
    var shapes = ints(7)
    shapes.append(agg([Word.Integer, Word.Integer], 16, 8))
    shapes.append(Shape.scalar(Class.Int))
    var p = place(shapes)
    at(p, 7, [stk(8), stk(16)])
    at(p, 8, [stk(24)])
    area(p, 32, 16)


def test_a_register_too_few_leaves_it_to_a_later_argument() raises:
    # long t16(long a, ..., long e, struct { long a, b; } s, long h)
    var shapes = ints(5)
    shapes.append(agg([Word.Integer, Word.Integer], 16, 8))
    shapes.append(Shape.scalar(Class.Int))
    var p = place(shapes)
    at(p, 5, [stk(0), stk(8)])
    at(p, 6, [reg(Reg.R9)])
    area(p, 16, 16)


def test_mixed_eightbytes_take_one_register_of_each_kind() raises:
    # double take_pair(long a, ..., long e, struct { long a; double b; } p, long f)
    var shapes = ints(5)
    shapes.append(agg([Word.Integer, Word.Sse], 16, 8))
    shapes.append(Shape.scalar(Class.Int))
    var p = place(shapes)
    at(p, 5, [reg(Reg.R9), xmm(0)])
    at(p, 6, [stk(0)])
    area(p, 16, 16)


def test_an_sse_register_too_few_leaves_it_to_a_later_float() raises:
    # double sx(double a, ..., double g, struct { double a, b; } s, double h)
    var shapes = floats(7)
    shapes.append(agg([Word.Sse, Word.Sse], 16, 8))
    shapes.append(Shape.scalar(Class.Sse))
    var p = place(shapes)
    at(p, 7, [stk(0), stk(8)])
    at(p, 8, [xmm(7)])
    area(p, 16, 16)


def test_a_float128_takes_one_whole_sse_register() raises:
    # __float128 take_f128(struct { __float128 q; } s)
    var shapes = List[Shape]()
    shapes.append(agg([Word.Sse, Word.SseUp], 16, 16))
    var p = place(shapes)
    at(p, 0, [xmm(0), xmm(0)])


def test_a_no_class_eightbyte_takes_no_register() raises:
    var shapes = List[Shape]()
    shapes.append(agg([Word.NoClass, Word.Integer], 16, 8))
    shapes.append(Shape.scalar(Class.Int))
    var p = place(shapes)
    at(p, 0, [None, reg(Reg.Rdi)])
    at(p, 1, [reg(Reg.Rsi)])


def test_an_aggregate_of_size_0_passes_nothing() raises:
    var shapes = List[Shape]()
    shapes.append(Shape.aggregate(ByValue(Classes(False, []), 0, 1)))
    shapes.append(Shape.scalar(Class.Int))
    var p = place(shapes)
    at(p, 0, [])
    at(p, 1, [reg(Reg.Rdi)])
    area(p, 0, 16)


def test_classes_that_cleanup_never_gives_go_on_the_stack() raises:
    var shapes = List[Shape]()
    shapes.append(agg([Word.X87, Word.X87Up], 16, 16))
    shapes.append(agg([Word.SseUp], 8, 8))
    shapes.append(agg([Word.Integer, Word.Memory], 16, 8))
    var p = place(shapes)
    at(p, 0, [stk(0), stk(8)])
    at(p, 1, [stk(16)])
    at(p, 2, [stk(24), stk(32)])
    assert_true(not returned(Classes(False, [Word.SseUp])))
    assert_true(not returned(Classes(False, [Word.X87Up, Word.X87])))


def back(c: Classes, want: List[Back]) raises:
    """Fails unless a result of the classes `c` comes back at `want`."""
    var got = returned(c)
    assert_true(
        Bool(got) and got.value() == want, String(c, " comes back elsewhere")
    )


def test_mixed_results_come_back_in_rax_and_xmm0() raises:
    # struct { long a; double b; } ret_pair(long a)
    back(
        Classes(False, [Word.Integer, Word.Sse]),
        [Back.reg(Reg.Rax), Back.xmm(0)],
    )
    # struct { double a; long b; } rdl(double a, long b)
    back(
        Classes(False, [Word.Sse, Word.Integer]),
        [Back.xmm(0), Back.reg(Reg.Rax)],
    )


def test_two_eightbytes_of_a_kind_take_its_next_registers() raises:
    back(
        Classes(False, [Word.Integer, Word.Integer]),
        [Back.reg(Reg.Rax), Back.reg(Reg.Rdx)],
    )
    back(Classes(False, [Word.Sse, Word.Sse]), [Back.xmm(0), Back.xmm(1)])


def test_a_float128_and_a_long_double_result() raises:
    # struct { __float128 q; } ret_f128(...), struct { long double x; } ret_ld(...)
    back(Classes(False, [Word.Sse, Word.SseUp]), [Back.xmm(0), Back.xmm(0)])
    back(Classes(False, [Word.X87, Word.X87Up]), [Back.st0(), Back.st0()])


def test_a_large_result_comes_back_in_memory() raises:
    # struct { long a, b, c; } ret_big(long a)
    assert_true(not returned(Classes.in_memory()))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
