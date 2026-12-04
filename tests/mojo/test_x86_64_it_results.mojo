"""How `ret` and `call` move any number of results (pmatos/funk#31,
ADR-2026-10-30-1232): one or two eightbytes in `%rax` and `%rdx`, more
in a result area at the bottom of the caller's frame, whose address the
call passes first, so that the callee's parameters move along by one. A
result of a width that the backend does not lower is reported where it
is defined.

The port of funk's `crates/funk-x86-64/tests/results.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.ir.module import Module
from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.files import write_file
from monk_x86_64.program import compile
from x86_64_common import compiled, shown
from x86_64_it_c_common import after, assert_has, before, module_with
from x86_64_memory_common import matches
from x86_64_run import built_program, fresh_dir, run


def module(funcs: String) raises -> Module:
    """The module of the functions `funcs`, with the locations `@0`,
    unknown, and `@1`, in `r.c`."""
    return module_with(funcs, '  @0 = unknown\n  @1 = "r.c":2:3 to 2:9\n')


def lowered(funcs: String) raises -> String:
    """The module's assembly of the functions `funcs`."""
    return compiled(module(funcs)).module


def pair() -> String:
    """`@pair` returns two results, and `@use` calls it."""
    return String(
        (
            "func @pair(%a: i64, %b: i1) -> i64, i1 {\n^entry:\n  ret %a, %b"
            " @0\n}\n\n"
        ),
        "func @use(%a: i64, %b: i1) -> i1 {\n^entry:\n  ",
        "%x: i64, %y: i1 = call @pair %a, %b @0\n  ret %y @0\n}\n",
    )


def test_two_results_come_back_in_rax_and_rdx() raises:
    var asm = lowered(pair())
    assert_has(
        asm,
        [
            "# ret %a, %b @0",
            "movq\t-8(%rbp), %rax",
            "movq\t-16(%rbp), %rdx",
            "andl\t$1, %edx",
            "leave",
        ],
    )
    assert_has(
        asm,
        [
            "call\tpair",
            "movq\t%rax, -24(%rbp)",
            "movq\t%rdx, -32(%rbp)",
            "# ret %y @0",
        ],
    )


def test_a_c_caller_observes_each_marked_integer_result() raises:
    # The assembly callers set unspecified upper argument bits and observe
    # the complete low 32 result bits. The host checks the actual registers.
    var p = compiled(
        module(
            """func @signedByte(%x: i8) -> i8 sext {
^e:
  ret %x @0
}

func @unsignedByte(%x: i8) -> i8 zext {
^e:
  ret %x @0
}

func @signedBit(%x: i1) -> i1 sext {
^e:
  ret %x @0
}
"""
        )
    )
    p.module += """
.text
.globl fromSignedByte, fromUnsignedByte, fromSignedBit
fromSignedByte:
    movl $0x5a5a0080, %edi
    jmp signedByte
fromUnsignedByte:
    movl $0x5a5a0080, %edi
    jmp unsignedByte
fromSignedBit:
    movl $0x5a5a0001, %edi
    jmp signedBit
"""
    var dir = fresh_dir("marked-returns")
    var obj = built_program(p, String(dir, "/module")).object
    var source = String(dir, "/host.c")
    write_file(
        source,
        """#include <stdint.h>
extern uint32_t fromSignedByte(void), fromUnsignedByte(void), fromSignedBit(void);
int main(void) {
    return !(fromSignedByte() == UINT32_C(0xffffff80) &&
             fromUnsignedByte() == UINT32_C(0x00000080) &&
             fromSignedBit() == UINT32_C(0xffffffff));
}
""",
    )
    var host = String(dir, "/host")
    var linked = run("gcc", ["-o", host, source, obj])
    assert_equal(linked.status, 0, linked.stderr)
    var observed = run(host, [])
    assert_equal(observed.status, 0, observed.stderr)


def test_a_marked_result_after_an_i128_occupies_its_own_eightbyte() raises:
    var asm = lowered(
        """func @marked(%x: i128, %y: i8, %z: i16) -> i128, i8 sext, i16 zext {
^entry:
  ret %x, %y, %z @0
}
"""
    )
    assert_has(
        asm,
        [
            "movsbq\t%cl, %rcx",
            "movq\t%rcx, 16(%rax)",
            "movq\t-32(%rbp), %rcx",
            "movzwl\t%cx, %ecx",
            "movq\t%rcx, 24(%rax)",
        ],
    )


def triple() -> String:
    """`@triple` returns three results, and `@use` calls it."""
    return String(
        "func export @triple(%a: i8, %b: i16) -> i16, i8, i1 {\n^entry:\n  ",
        "%t: i1 = const true @0\n  ret %b, %a, %t @0\n}\n\n",
        "func @use(%a: i8, %b: i16) -> i8 {\n^entry:\n  ",
        "%x: i16, %y: i8, %z: i1 = call @triple %a, %b @0\n  ret %y @0\n}\n",
    )


def test_more_results_go_in_the_area_whose_address_arrives_first() raises:
    """The address of the area arrives in `%rdi` and is kept in the slot
    after the values; `ret` writes each result there and returns the
    address."""
    var asm = lowered(triple())
    assert_has(
        asm,
        [
            "subq\t$32, %rsp",
            "movq\t%rdi, -32(%rbp)",
            "movq\t%rsi, -8(%rbp)",
            "movq\t%rdx, -16(%rbp)",
        ],
    )
    assert_has(
        asm,
        [
            "# ret %b, %a, %t @0",
            "movq\t-32(%rbp), %rax",
            "movq\t-16(%rbp), %rcx",
            "movq\t%rcx, 0(%rax)",
            "movq\t-8(%rbp), %rcx",
            "movq\t%rcx, 8(%rax)",
            "movq\t-24(%rbp), %rcx",
            "andl\t$1, %ecx",
            "movq\t%rcx, 16(%rax)",
            "leave",
        ],
    )


def test_a_caller_passes_the_area_in_its_frame_and_copies_each_result_out() raises:
    """The caller's frame holds its five values, the slot for the area's
    address and, at its bottom, the area of 32 bytes: 48 + 32 bytes."""
    var asm = lowered(triple())
    var caller = after(asm, "use:\n")
    assert_has(
        caller,
        [
            "subq\t$80, %rsp",
            "movq\t%rdi, -8(%rbp)",
            "movq\t%rsi, -16(%rbp)",
        ],
    )
    assert_has(
        caller,
        [
            "leaq\t-80(%rbp), %rax",
            "movq\t%rax, -48(%rbp)",
            "movq\t-48(%rbp), %rdi",
            "movq\t-8(%rbp), %rsi",
            "movq\t-16(%rbp), %rdx",
            "call\ttriple",
            "movq\t-80(%rbp), %rax",
            "movq\t%rax, -24(%rbp)",
            "movq\t-72(%rbp), %rax",
            "movq\t%rax, -32(%rbp)",
            "movq\t-64(%rbp), %rax",
            "movq\t%rax, -40(%rbp)",
            "# ret %y @0",
        ],
    )


def test_the_area_s_address_moves_the_sixth_argument_to_the_stack() raises:
    """With the area's address first, a sixth argument goes on the stack,
    and the callee reads it there."""
    var params = List[String]()
    var args = List[String]()
    for k in range(6):
        params.append(String("%p", k, ": i32"))
        args.append(String("%p", k))
    var ps = String(", ").join(params)
    var asm = lowered(
        String(
            "func @g(",
            ps,
            ") -> i32, i32, i32 {\n^entry:\n  ret %p5, %p4, %p0 @0\n}\n\n",
            "func @f(",
            ps,
            ") -> i32 {\n^entry:\n  %x: i32, %y: i32, %z: i32 = call @g ",
            String(", ").join(args),
            " @0\n  ret %x @0\n}\n",
        )
    )
    assert_has(
        asm,
        [
            "movq\t%rdi, -56(%rbp)",
            "movq\t%rsi, -8(%rbp)",
            "movq\t%rdx, -16(%rbp)",
            "movq\t%rcx, -24(%rbp)",
            "movq\t%r8, -32(%rbp)",
            "movq\t%r9, -40(%rbp)",
            "movq\t16(%rbp), %rax",
            "movq\t%rax, -48(%rbp)",
        ],
    )
    assert_has(
        asm,
        [
            "subq\t$8, %rsp",
            "pushq\t-48(%rbp)",
            "movq\t-80(%rbp), %rdi",
            "movq\t-8(%rbp), %rsi",
            "movq\t-16(%rbp), %rdx",
            "movq\t-24(%rbp), %rcx",
            "movq\t-32(%rbp), %r8",
            "movq\t-40(%rbp), %r9",
            "call\tg",
            "addq\t$16, %rsp",
        ],
    )


def test_no_result_and_one_result_need_no_area() raises:
    """A function with no result or one result, and a call of one, compile
    as before the convention for more."""
    var asm = lowered(
        String(
            "func @one(%a: i1) -> i1 {\n^entry:\n  ret %a @0\n}\n\n",
            "func @none(%a: i1) {\n^entry:\n  %b: i1 = call @one %a @0\n  ",
            "call @none %b @0\n  ret @0\n}\n",
        )
    )
    assert_has(asm, ["subq\t$16, %rsp", "movq\t%rdi, -8(%rbp)"])
    assert_has(
        asm,
        [
            "# ret %a @0",
            "movq\t-8(%rbp), %rax",
            "andl\t$1, %eax",
            "leave",
        ],
    )
    assert_has(
        asm,
        [
            "call\tone",
            "movq\t%rax, -16(%rbp)",
            "# call @none %b @0",
            "movq\t-16(%rbp), %rdi",
            "call\tnone",
            "# ret @0",
            "leave",
        ],
    )
    assert_true("leaq" not in asm, asm)


def placed(d: Diagnostic) -> String:
    """Where `d` is and what it says: its function, op index, location
    and message, `None` for each part it lacks."""
    var func = String("None")
    if d.func:
        func = d.func.value()
    var op = String("None")
    if d.op:
        op = String(d.op.value())
    var loc = String("None")
    if d.loc:
        loc = String(d.loc.value())
    return String(func, " ", op, " ", loc, " ", d.message)


def test_a_result_of_a_width_the_backend_does_not_lower_is_reported_at_its_op() raises:
    """Each type the backend does not lower, an integer width or a float
    format, is reported once, where its value is defined: a call's result
    at the call, with its location."""
    for t in ["i7", "i256", "f16", "bf16", "f128", "float(5, 2)"]:
        var why = String(
            "the x86-64 backend lowers i1, i8, i16, i32, i64, i128, f32, f64",
            " and pointers, not ",
            t,
        )
        var m = module(
            String(
                "func @g(%a: i64, %b: ",
                t,
                ") -> i64, ",
                t,
                ", i64 {\n^entry:\n  ret %a, %b, %a @0\n}\n\n",
                "func @f(%a: i64, %b: ",
                t,
                ") -> i64 {\n^entry:\n  %x: i64, %y: ",
                t,
                ", %z: i64 = call @g %a, %b @1\n  ret %z @0\n}\n",
            )
        )
        var ds = List[Diagnostic]()
        try:
            _ = compile(m)
        except e:
            ds = e^
        var at = List[String]()
        for d in ds:
            at.append(placed(d))
        var param = String("parameter %b: ", why)
        var result = String("%y: ", why)
        var want: List[String] = [
            String("g None @0 ", param),
            String("f None @1 ", param),
            String("f 0 @1 ", result),
        ]
        assert_equal(
            String("\n").join(at),
            String("\n").join(want),
            String(t, ": ", shown(ds)),
        )


def test_the_wrapper_passes_an_area_and_prints_every_result_in_order() raises:
    """The entry wrapper provides an area too, and prints every result."""
    var entry = compiled(module(triple())).entry
    var wrapper = before(after(entry, "__funk_entry_0:\n"), "\tret\n")
    # Two argument slots, which then hold results, a third result slot,
    # the slot for the area's address, and the area.
    assert_has(wrapper, ["subq\t$64, %rsp"])
    assert_has(
        wrapper,
        [
            "leaq\t-64(%rbp), %rax",
            "movq\t%rax, -32(%rbp)",
            "movq\t-32(%rbp), %rdi",
            "movq\t-8(%rbp), %rsi",
            "movq\t-16(%rbp), %rdx",
            "call\ttriple",
            "movq\t-64(%rbp), %rax",
            "movq\t%rax, -8(%rbp)",
        ],
    )
    var printed = List[String]()
    for l in wrapper.splitlines():
        if l.startswith("\tmovl\t$") and l.endswith(", %esi"):
            printed.append(String(l))
    var want: List[String] = [
        "\tmovl\t$8, %esi",
        "\tmovl\t$16, %esi",
        "\tmovl\t$16, %esi",
        "\tmovl\t$8, %esi",
        "\tmovl\t$1, %esi",
    ]
    assert_equal(String("\n").join(printed), String("\n").join(want))
    assert_equal(matches(wrapper, "call\t__funk_rt_value"), 3)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
