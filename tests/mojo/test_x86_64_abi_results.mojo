"""Tests of the result convention: the layout, and the code of both sides.
The tests of funk's `abi/results_tests.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.ir.attr import Type
from monk_x86_64.abi.results import Area, Layout, Place, fits
from monk_x86_64.asm import Asm, Mem, Reg
from monk_x86_64.width import Class


def of_widths(widths: List[UInt32]) raises -> Layout:
    """The layout of integer results of the widths `widths`: at most 64,
    or 128."""
    var classes = List[Class]()
    for w in widths:
        classes.append(Class.int(Int((w + 63) // 64)))
    return Layout.of_classes(classes)


def shown(places: List[Place]) -> String:
    """The places, for a test's message."""
    var out = String()
    for p in places:
        out += String(p, " ")
    return out^


def layout_is(widths: List[UInt32], places: List[Place], area: Int32) raises:
    """Fails the test unless results of `widths` take `places` and an
    area of `area` bytes."""
    var l = of_widths(widths)
    assert_true(l.places() == places, shown(l.places()))
    assert_equal(l.area(), area)


def area(offsets: List[Int32]) -> List[Place]:
    """Places at each of `offsets` of the area."""
    var out = List[Place]()
    for at in offsets:
        out.append(Place.area(at))
    return out^


def test_one_or_two_eightbytes_come_back_in_rax_then_rdx() raises:
    var rax = Place.reg(Reg.Rax)
    var rdx = Place.reg(Reg.Rdx)
    layout_is([], [], 0)
    for w in [UInt32(1), 8, 16, 32, 64]:
        layout_is([w], [rax.copy()], 0)
        layout_is([w, 64], [rax.copy(), rdx.copy()], 0)
        layout_is([64, w], [rax.copy(), rdx.copy()], 0)
    # One i128 alone: its low half in %rax, its high half in %rdx.
    layout_is([128], [rax.copy(), rdx.copy()], 0)
    var all: List[List[UInt32]] = [[], [8], [1, 64], [128]]
    for widths in all:
        var l = of_widths(widths)
        assert_true(not l.in_memory())
        assert_equal(l.hidden_arguments(), 0)


def places(cs: List[Class]) raises -> Tuple[List[Place], Int32]:
    """The places and area of results of the classes `cs`."""
    var l = Layout.of_classes(cs)
    return (l.places(), l.area())


def test_float_results_come_back_in_xmm0_then_xmm1() raises:
    """Floats come back as System V returns a structure of their
    eightbytes: each SSE eightbyte in the next of `%xmm0` and `%xmm1`,
    each INTEGER one in the next of `%rax` and `%rdx`, and three or more
    in the area, as gcc and clang return `struct { double a; long b; }` and
    the like."""
    comptime I = Class.Int
    comptime P = Class.Pair
    comptime F = Class.Sse
    var rax = Place.reg(Reg.Rax)
    var x0 = Place.xmm(0)
    var x1 = Place.xmm(1)
    var p = places([F])
    assert_true(p[0] == [x0.copy()] and p[1] == 0)
    p = places([F, F])
    assert_true(p[0] == [x0.copy(), x1.copy()] and p[1] == 0)
    p = places([F, I])
    assert_true(p[0] == [x0.copy(), rax.copy()] and p[1] == 0)
    p = places([I, F])
    assert_true(p[0] == [rax.copy(), x0.copy()] and p[1] == 0)
    p = places([F, I, F])
    assert_true(p[0] == area([0, 8, 16]) and p[1] == 32)
    p = places([F, P])
    assert_true(p[0] == area([0, 16, 24]) and p[1] == 32)
    var l = Layout.of_classes([I, F])
    var s = slots(2)
    var a = Asm()
    l.give(a, None, [(s[0], UInt32(1)), (s[1], UInt32(64))])
    assert_equal(
        a^.finish(),
        "\tmovq\t-8(%rbp), %rax\n\tandl\t$1, %eax\n\tmovq\t-16(%rbp), %xmm0\n",
    )
    var b = Asm()
    l.receive(b, None, s)
    assert_equal(
        b^.finish(), "\tmovq\t%rax, -8(%rbp)\n\tmovq\t%xmm0, -16(%rbp)\n"
    )


def test_three_eightbytes_or_more_go_in_an_area_of_eightbytes() raises:
    layout_is([8, 16, 1], area([0, 8, 16]), 32)
    layout_is([64, 64, 64, 64], area([0, 8, 16, 24]), 32)
    var widths: List[UInt32] = [1, 8, 16, 32, 64, 1, 8, 16, 32]
    var offsets = List[Int32]()
    for k in range(9):
        offsets.append(Int32(8 * k))
    layout_is(widths, area(offsets), 80)
    var l = of_widths([64, 64, 64])
    assert_true(l.in_memory())
    assert_equal(l.hidden_arguments(), 1)


def test_an_i128_among_several_results_is_16_byte_aligned_in_the_area() raises:
    """An i128 among other results takes two eightbytes at a multiple of 16,
    its low half first, as C lays out an `__int128` member."""
    layout_is([64, 128], area([0, 16, 24]), 32)
    layout_is([128, 64], area([0, 8, 16]), 32)
    layout_is([128, 128], area([0, 8, 16, 24]), 32)
    layout_is([1, 128, 8], area([0, 16, 24, 32]), 48)
    layout_is([8, 16, 128], area([0, 8, 16, 24]), 32)


def test_a_type_the_backend_does_not_lower_counts_as_one_eightbyte() raises:
    var types: List[Type] = [
        Type.word("i7"),
        Type.word("i64"),
        Type.word("i33"),
    ]
    var l = Layout.of_types(types)
    assert_true(l.places() == area([0, 8, 16]))


def slots(n: Int) -> List[Mem]:
    """The slots `-8(%rbp)` down to `-8n(%rbp)`."""
    var out = List[Mem]()
    for k in range(1, n + 1):
        out.append(Mem(Int32(-8 * k)))
    return out^


def given(
    l: Layout, address: Optional[Mem], from_: List[Tuple[Mem, UInt32]]
) raises -> String:
    """The code of `ret` that gives results from `from_`."""
    var a = Asm()
    l.give(a, address, from_)
    return a^.finish()


def test_ret_gives_results_in_registers_and_an_i1_as_0_or_1() raises:
    var l = of_widths([1, 8])
    var s = slots(2)
    assert_equal(
        given(l, None, [(s[0], UInt32(1)), (s[1], UInt32(8))]),
        "\tmovq\t-8(%rbp), %rax\n\tandl\t$1, %eax\n\tmovq\t-16(%rbp), %rdx\n",
    )
    assert_equal(
        given(l, None, [(s[0], UInt32(64)), (s[1], UInt32(1))]),
        "\tmovq\t-8(%rbp), %rax\n\tmovq\t-16(%rbp), %rdx\n\tandl\t$1, %edx\n",
    )
    var one = of_widths([32])
    assert_equal(
        given(one, None, [(s[0], UInt32(32))]), "\tmovq\t-8(%rbp), %rax\n"
    )
    var none = of_widths([])
    assert_equal(given(none, None, []), "")


def fails_to_give(
    l: Layout, address: Optional[Mem], from_: List[Tuple[Mem, UInt32]]
) -> Bool:
    """Whether `give` refuses."""
    var a = Asm()
    try:
        l.give(a, address, from_)
    except:
        return True
    return False


def test_ret_writes_results_in_memory_and_returns_the_area_s_address() raises:
    var l = of_widths([16, 1, 64])
    var s = slots(4)
    var from_: List[Tuple[Mem, UInt32]] = [
        (s[0], UInt32(16)),
        (s[1], UInt32(1)),
        (s[2], UInt32(64)),
    ]
    assert_equal(
        given(l, s[3], from_),
        String(
            "\tmovq\t-32(%rbp), %rax\n",
            "\tmovq\t-8(%rbp), %rcx\n\tmovq\t%rcx, 0(%rax)\n",
            (
                "\tmovq\t-16(%rbp), %rcx\n\tandl\t$1, %ecx\n\tmovq\t%rcx,"
                " 8(%rax)\n"
            ),
            "\tmovq\t-24(%rbp), %rcx\n\tmovq\t%rcx, 16(%rax)\n",
        ),
    )
    assert_true(fails_to_give(l, None, from_))
    assert_true(fails_to_give(l, s[3], [from_[0], from_[1]]))


def test_a_caller_stores_each_result_as_it_comes() raises:
    var s = slots(3)
    var two = of_widths([1, 16])
    var a = Asm()
    two.receive(a, None, [s[0], s[1]])
    assert_equal(
        a^.finish(), "\tmovq\t%rax, -8(%rbp)\n\tmovq\t%rdx, -16(%rbp)\n"
    )
    var three = of_widths([8, 8, 8])
    var at = Area(Mem(-32), Mem(-64))
    var b = Asm()
    three.pass_area(b, at)
    assert_equal(
        b^.finish(), "\tleaq\t-64(%rbp), %rax\n\tmovq\t%rax, -32(%rbp)\n"
    )
    var c = Asm()
    three.receive(c, at, s)
    assert_equal(
        c^.finish(),
        String(
            "\tmovq\t-64(%rbp), %rax\n\tmovq\t%rax, -8(%rbp)\n",
            "\tmovq\t-56(%rbp), %rax\n\tmovq\t%rax, -16(%rbp)\n",
            "\tmovq\t-48(%rbp), %rax\n\tmovq\t%rax, -24(%rbp)\n",
        ),
    )
    var asm = Asm()
    var refused = False
    try:
        three.receive(asm, None, s)
    except:
        refused = True
    assert_true(refused)
    assert_equal(asm^.finish(), "", "a failed receive appends nothing")


def test_an_area_beyond_2_gib_is_refused() raises:
    """The area's size and every offset fit a signed 32-bit displacement."""
    assert_equal(fits(UInt64(Int32.max)), Int32.max)
    var refused = False
    try:
        _ = fits(1 << 31)
    except:
        refused = True
    assert_true(refused)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
