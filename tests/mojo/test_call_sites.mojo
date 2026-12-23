"""The validation of a call's markers `byval(i, @L)` on the extra operands of
a variadic declaration (#53, stage 7b): `sitesAllowed` in
`lean/Koan/Core/SigAttrs.lean` and the call rule of `Op.Valid` in
`lean/Koan/Core/Validation.lean`, as `dialects/core/call.mojo` checks them.

Run:
    uv run --locked --group mojo mojo run --Werror -I src -I tests/mojo \\
        tests/mojo/test_call_sites.mojo
"""

from std.testing import TestSuite

from common import one_func
from koan_checks import assert_messages, messages


comptime LAYOUTS = (
    "layout memory(1, unit(16), pointer(32), little)\n\n"
    "aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8,"
    " i64) {\n}\n\naggregate @far() memory(1) size(8) align(8) field(0, i64)"
    " {\n}\n\n"
)
"""Memory 1, of 16-bit units, and two layouts: `@pair` in memory 0 and
`@far` in memory 1."""


def caller(declaration: String, call: String) -> String:
    """A module with the two layouts, `declaration`, and a function whose
    operands are an `i32`, two `ptr`s and a `ptr(1)`, which calls `call`
    for an `i32`."""
    return one_func(
        String(
            LAYOUTS,
            declaration,
            "\nfunc @f(%x: i32, %p: ptr, %q: ptr, %r: ptr(1)) -> i32 {\n^e:\n",
            "  %n: i32 = call ",
            call,
            " @0\n  ret %n @0\n}\n",
        )
    )


comptime PRINTF = "extern @printf(%fmt: ptr, ...) -> i32 {\n}\n"
"""A variadic declaration with one fixed parameter."""


def test_a_call_marks_extra_operands_of_a_variadic_declaration() raises:
    assert_messages(
        messages(caller(PRINTF, "@printf byval(1, @pair) %p, %q")), []
    )
    assert_messages(
        messages(
            caller(PRINTF, "@printf byval(1, @pair) byval(2, @pair) %p, %q, %p")
        ),
        [],
    )
    assert_messages(
        messages(caller(PRINTF, "@printf byval(2, @far) %p, %x, %r")), []
    )
    assert_messages(
        messages(caller(PRINTF, "@printf byval(2, @pair) %p, %x, %q")), []
    )


def test_a_marker_names_an_extra_operand_it_passes() raises:
    assert_messages(
        messages(caller(PRINTF, "@printf byval(0, @pair) %p, %q")),
        [
            "call @printf marks operand 0, a fixed parameter, which only the"
            " declaration marks"
        ],
    )
    assert_messages(
        messages(caller(PRINTF, "@printf byval(2, @pair) %p, %q")),
        ["call @printf marks operand 2, which it does not pass"],
    )
    assert_messages(
        messages(
            caller(
                PRINTF,
                "@printf byval(99999999999999999999, @pair) %p, %q",
            )
        ),
        [
            "call @printf marks operand 99999999999999999999, which it does not"
            " pass"
        ],
    )


def test_markers_name_their_operands_in_ascending_order() raises:
    var order = (
        "call @printf marks operand 1 after a later or the same operand;"
        " markers name operands in ascending order"
    )
    assert_messages(
        messages(
            caller(PRINTF, "@printf byval(2, @pair) byval(1, @pair) %p, %q, %p")
        ),
        [order],
    )
    assert_messages(
        messages(
            caller(PRINTF, "@printf byval(1, @pair) byval(1, @pair) %p, %q")
        ),
        [order],
    )


def test_a_marked_operand_is_a_pointer_of_its_layout_s_memory() raises:
    var not_ptr = (
        "call @printf marks operand 1 byval(@pair), but the operand is not a"
        " ptr of the memory of a layout so named"
    )
    assert_messages(
        messages(caller(PRINTF, "@printf byval(1, @pair) %p, %x")), [not_ptr]
    )
    assert_messages(
        messages(caller(PRINTF, "@printf byval(1, @pair) %p, %r")),
        [
            "call @printf marks operand 1 byval(@pair), but the operand is not"
            " a ptr of the memory of a layout so named"
        ],
    )
    assert_messages(
        messages(caller(PRINTF, "@printf byval(1, @far) %p, %q")),
        [
            "call @printf marks operand 1 byval(@far), but the operand is not"
            " a ptr of the memory of a layout so named"
        ],
    )
    assert_messages(
        messages(caller(PRINTF, "@printf byval(1, @none) %p, %q")),
        [
            "call @printf marks operand 1 byval(@none), but the operand is not"
            " a ptr of the memory of a layout so named"
        ],
    )


def test_only_a_call_to_a_variadic_declaration_carries_markers() raises:
    assert_messages(
        messages(
            caller(
                "extern @two(%a: ptr, %b: ptr) -> i32 {\n}\n",
                "@two byval(1, @pair) %p, %q",
            )
        ),
        [
            "call @two marks operand 1, a fixed parameter, which only the"
            " declaration marks"
        ],
    )
    assert_messages(
        messages(
            caller(
                (
                    "func @own(%a: ptr, %b: ptr) -> i32 {\n^e:\n  %z: i32 ="
                    " const 0 @0\n  ret %z @0\n}\n"
                ),
                "@own byval(1, @pair) %p, %q",
            )
        ),
        [
            "call @own marks an operand byval, but @own is a function, whose"
            " signature carries its markers"
        ],
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
