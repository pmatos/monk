"""The tests of funk's `frame.rs`."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_x86_64.abi.results import Area
from monk_x86_64.asm import Asm, Mem
from monk_x86_64.frame import PAGE, Frame, displacement, prologue, size_for
from x86_64_common import all_funcs


def frames(text: String) raises -> List[Frame]:
    """The frame of each function of `text`."""
    var out = List[Frame]()
    for f in all_funcs(text):
        out.append(Frame(f))
    return out^


def test_every_value_has_its_own_slot_in_order() raises:
    var text = (
        "func @f(%a: i32, %b: i32) -> i32 {\n^entry:\n  %c: i32 = add %a, %b"
        " @0\n  ret %c @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
    )
    var frame = frames(text)[0].copy()
    assert_equal(frame.slot("a").value(), Mem(-8))
    assert_equal(frame.slot("b").value(), Mem(-16))
    assert_equal(frame.slot("c").value(), Mem(-24))
    assert_false(Bool(frame.slot("d")))
    assert_equal(frame.size(), 32)


def test_an_i128_takes_two_slots_with_its_low_half_below() raises:
    var text = (
        "func @f(%a: i128, %b: i8, %c: i128) -> i128 {\n^entry:\n  %d: i128 ="
        " add %a, %c @0\n  ret %d @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
    )
    var frame = frames(text)[0].copy()
    assert_equal(frame.slot("a").value(), Mem(-16))
    assert_equal(frame.slot("b").value(), Mem(-24))
    assert_equal(frame.slot("c").value(), Mem(-40))
    assert_equal(frame.slot("d").value(), Mem(-56))
    assert_equal(frame.size(), 64)


def test_a_frame_holds_what_results_in_memory_need() raises:
    """After the values: the slot for the function's own result area's
    address, the slot for the address it passes, and at the bottom the
    largest area that one of its calls needs (ADR-2026-10-30-1232)."""
    var text = String(
        (
            "func @three() -> i8, i8, i8 {\n^entry:\n  %c: i8 = const 1 @0\n "
            " ret %c, %c, %c @0\n}\n\n"
        ),
        "func @five() -> i8, i8, i8, i8, i8 {\n^entry:\n  ",
        (
            "%a: i8, %b: i8, %c: i8 = call @three @0\n  ret %a, %b, %c, %a, %b"
            " @0\n}\n\n"
        ),
        (
            "func @f() -> i8, i8 {\n^entry:\n  %a: i8, %b: i8, %c: i8 = call"
            " @three @0\n  "
        ),
        (
            "%d: i8, %e: i8, %f: i8, %g: i8, %h: i8 = call @five @0\n  ret %a,"
            " %h @0\n}\n\n"
        ),
        "locs {\n  @0 = unknown\n}\n",
    )
    var fs = frames(text)
    assert_equal(fs[0].results_address().value(), Mem(-16))
    assert_false(Bool(fs[0].result_area()))
    assert_equal(fs[0].size(), 16)
    assert_equal(fs[1].results_address().value(), Mem(-32))
    assert_equal(fs[1].result_area().value(), Area(Mem(-40), Mem(-80)))
    assert_equal(fs[1].size(), 48 + 32)
    assert_false(Bool(fs[2].results_address()))
    assert_equal(fs[2].result_area().value(), Area(Mem(-72), Mem(-128)))
    assert_equal(fs[2].size(), 80 + 48)
    assert_equal(fs[2].slot("h").value(), Mem(-64))


def test_an_i128_among_results_in_memory_counts_two_slots_and_16_bytes() raises:
    """The slots for the addresses come after both slots of each `i128`,
    and an area holds each `i128` result in 16 bytes, 16-byte aligned."""
    var text = String(
        (
            "func @g(%a: i128) -> i8, i128 {\n^entry:\n  %b: i8 = trunc %a @0\n"
            "  ret %b, %a @0\n}\n\n"
        ),
        "func @f(%a: i128) -> i128, i128 {\n^entry:\n  ",
        "%b: i8, %c: i128 = call @g %a @0\n  ret %c, %a @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )
    var fs = frames(text)
    assert_equal(fs[0].slot("b").value(), Mem(-24))
    assert_equal(fs[0].results_address().value(), Mem(-32))
    assert_equal(fs[0].size(), 32)
    assert_equal(fs[1].slot("c").value(), Mem(-40))
    assert_equal(fs[1].results_address().value(), Mem(-48))
    assert_equal(fs[1].result_area().value(), Area(Mem(-56), Mem(-96)))
    assert_equal(fs[1].size(), 64 + 32)


def prologue_of(size: Int32) -> String:
    """The prologue of a frame of `size` bytes."""
    var asm = Asm()
    prologue(asm, size)
    return asm^.finish()


def test_a_frame_smaller_than_a_page_is_not_probed() raises:
    var start = "\tpushq\t%rbp\n\tmovq\t%rsp, %rbp\n"
    assert_equal(prologue_of(0), start)
    assert_equal(prologue_of(16), String(start, "\tsubq\t$16, %rsp\n"))
    assert_equal(prologue_of(4080), String(start, "\tsubq\t$4080, %rsp\n"))


def test_a_frame_of_one_page_is_probed() raises:
    """A frame of exactly a page is probed too: a call after a bare
    `subq $4096` would push its return address 4104 bytes below the last
    access, past a one-page guard region."""
    var probe = (
        "\tpushq\t%rbp\n\tmovq\t%rsp, %rbp\n\tmovl\t$1,"
        " %r11d\n1:\n\tsubq\t$4096, %rsp\n\torq\t$0,"
        " (%rsp)\n\tdecl\t%r11d\n\tjnz\t1b\n"
    )
    assert_equal(prologue_of(PAGE), probe)
    assert_equal(prologue_of(PAGE + 16), String(probe, "\tsubq\t$16, %rsp\n"))


def test_a_larger_frame_is_probed_a_page_at_a_time() raises:
    var probe = (
        "\tpushq\t%rbp\n\tmovq\t%rsp, %rbp\n\tmovl\t$2,"
        " %r11d\n1:\n\tsubq\t$4096, %rsp\n\torq\t$0,"
        " (%rsp)\n\tdecl\t%r11d\n\tjnz\t1b\n"
    )
    assert_equal(prologue_of(8192), probe)
    assert_equal(prologue_of(8192 + 48), String(probe, "\tsubq\t$48, %rsp\n"))
    var big = prologue_of(size_for(1 << 27).value())
    assert_true("\tmovl\t$262144, %r11d\n" in big, big)


def test_frames_stay_aligned_and_within_reach() raises:
    assert_equal(size_for(0).value(), 0)
    assert_equal(size_for(1).value(), 16)
    assert_equal(size_for(2).value(), 16)
    assert_equal(size_for(3).value(), 32)
    assert_equal(displacement(1).value(), -8)
    assert_false(Bool(size_for(1 << 28)))
    assert_equal(displacement(1 << 28).value(), Int32.min)
    assert_false(Bool(displacement((1 << 28) + 1)))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
