"""A program whose object file references a symbol it does not define links
with the host's C library, and one that does not stays static
(`docs/decisions/x86-64-backend.md#linking-with-the-host-c-library`).
Koan calls exercise the System V ABI against libc and a small C caller.
Assembly fixtures exercise the entry point when libc I/O fails. The port
of funk's `crates/funk-x86-64/tests/libc.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.ir.module import Module
from monk_x86_64.build import build_program
from monk_x86_64.program import compile
from monk_x86_64.files import write_file
from common import parse_ok
from monk_run import Ran
from x86_64_run import built, built_program, fresh_dir, holds, run, run_limited

comptime GREET = (
    "func @greet(%x: i32) -> i32 {\n^entry:\n  ret %x @0\n}\n\nlocs {\n  @0 ="
    " unknown\n}\n"
)
"""A module of one function, whose body the tests replace."""

comptime GREET_IN_C = (
    "\t.text\n"
    "\t.globl\tgreet\n"
    "\t.type\tgreet, @function\n"
    "greet:\n"
    "\tpushq\t%rbp\n"
    "\tmovq\t%rsp, %rbp\n"
    "\tsubq\t$16, %rsp\n"
    "\tmovl\t%edi, -4(%rbp)\n"
    "\tmovl\t%edi, %esi\n"
    "\tleaq\t.Lformat(%rip), %rdi\n"
    "\txorl\t%eax, %eax\n"
    "\tcall\tprintf\n"
    "\tmovl\t-4(%rbp), %eax\n"
    "\tincl\t%eax\n"
    "\tleave\n"
    "\tret\n"
    "\t.section\t.rodata\n"
    '.Lformat:\t.asciz\t"C got %d\\n"\n'
    '\t.section\t.note.GNU-stack,"",@progbits\n'
)
"""`greet(x)`: prints `C got X` with `printf`, then returns `x + 1`."""

comptime GREET_TO_FULL = (
    "\t.text\n"
    "\t.globl\tgreet\n"
    "\t.type\tgreet, @function\n"
    "greet:\n"
    "\tpushq\t%rbp\n"
    "\tmovq\t%rsp, %rbp\n"
    "\tleaq\t.Lpath(%rip), %rdi\n"
    "\tleaq\t.Lmode(%rip), %rsi\n"
    "\tcall\tfopen\n"
    "\tmovq\t%rax, %rsi\n"
    "\tleaq\t.Llost(%rip), %rdi\n"
    "\tcall\tfputs\n"
    "\tmovl\t$2, %eax\n"
    "\tleave\n"
    "\tret\n"
    "\t.section\t.rodata\n"
    '.Lpath:\t.asciz\t"/dev/full"\n'
    '.Lmode:\t.asciz\t"w"\n'
    '.Llost:\t.asciz\t"lost"\n'
    '\t.section\t.note.GNU-stack,"",@progbits\n'
)
"""`greet(x)`: writes `lost` to a stream on `/dev/full`, which it leaves
open with the bytes in its buffer, then returns 2. Standard output itself
can be written."""

comptime LOADER = "ld-linux-x86-64.so.2"
"""The dynamic loader's path, which only an executable that it loads
holds."""


def module(text: String) raises -> Module:
    """The core module of `text`."""
    return parse_ok(text)


def fresh(name: String) raises -> String:
    """A path for an executable named `name` in a fresh, empty
    directory."""
    return String(fresh_dir(String("libc-", name)), "/", name)


def greet_in_c(name: String, body: String) raises -> String:
    """`greet` built with its body written by hand as `body`."""
    var program = compile(module(GREET))
    program.module = body
    var exe = fresh(name)
    _ = built_program(program, exe)
    return exe^


def report(ran: Ran) -> String:
    """A run's exit status and what it wrote, as one string to compare."""
    return String(ran.status, "|", ran.stdout, "|", ran.stderr)


def test_a_function_that_calls_printf_runs_and_its_output_comes_first() raises:
    var exe = greet_in_c("greet", GREET_IN_C)
    assert_true(holds(exe, LOADER))
    var out = run(exe, ["@greet", "41"])
    assert_equal(
        report(out), report(Ran(0, 'C got 41\n{"values":["42"]}\n', ""))
    )


def test_a_declared_variadic_printf_receives_its_float_in_an_sse_register() raises:
    var text = (
        "global @fmt() size(6) align(1) const units(37, 46, 49, 102, 10, 0)"
        " {\n}\nextern @printf(%fmt: ptr, ...) -> i32 {\n}\nfunc @emit(%v: f64)"
        " -> i32 {\n^entry:\n  %fmt: ptr = globaladdr @fmt @0\n  %r: i32 = call"
        " @printf %fmt, %v @0\n  ret %r @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
    )
    var exe = fresh("variadic-float")
    _ = built(module(text), exe)
    var out = run(exe, ["@emit", "4609434218613702656"])  # binary64 1.5
    assert_equal(report(out), report(Ran(0, '1.5\n{"values":["4"]}\n', "")))


def test_libc_qsort_can_call_a_koan_comparator_larger_than_the_stack_limit() raises:
    var text = (
        "global @data() size(3) align(1) units(3, 1, 2) {\n}\nglobal @table()"
        " size(8) align(8) const addr(@cmp) {\n}\nextern @qsort(%base: ptr, %n:"
        " i64, %size: i64, %cmp: ptr) {\n}\nfunc @cmp(%a: ptr, %b: ptr) -> i32"
        " {\n^e:\n  %scratch: ptr = alloca stack i8 2097152 @0\n  %x: i8 = load"
        " nonatomic %a @0\n  %y: i8 = load nonatomic %b @0\n  %xx: i32 = zext"
        " %x @0\n  %yy: i32 = zext %y @0\n  %r: i32 = sub %xx, %yy @0\n  ret %r"
        " @0\n}\nfunc @sort() -> i8 {\n^e:\n  %a: ptr = globaladdr @data @0\n "
        " %slot: ptr = globaladdr @table @0\n  %cmp: ptr = load nonatomic %slot"
        " @0\n  %n: i64 = const 3 @0\n  %size: i64 = const 1 @0\n  call @qsort"
        " %a, %n, %size, %cmp @0\n  %first: i8 = load nonatomic %a @0\n  ret"
        " %first @0\n}\nfunc @start() -> i8 {\n^e:\n  %r: i8 = call @sort @0\n "
        " ret %r @0\n}\nlocs {\n  @0 = unknown\n}\n"
    )
    var exe = fresh("qsort-callback")
    _ = built(module(text), exe)
    var out = run_limited(["-s 1024"], exe, ["--memory", "@start"])
    assert_equal(out.status, 0, out.stderr)
    assert_true(
        out.stdout.startswith('{"values":["1"],"memory":[{"global":"@data",'),
        out.stdout,
    )
    assert_true('"units":"010203"' in out.stdout, out.stdout)


def test_a_c_callee_reads_extended_arguments_in_registers_and_on_the_stack() raises:
    var text = (
        "extern @checkArgs(%s: i8 sext, %z: i8 zext, %b: i1 zext, %n: i1 sext,"
        " %a: i16 sext, %c: i16 zext, %d: i16 sext, %e: i8 zext) -> i32 {\n}\n"
        "func @forward(%x: i8, %h: i16, %b: i1) -> i32 {\n^e:\n"
        "  %r: i32 = call @checkArgs %x, %x, %b, %b, %h, %h, %h, %x @0\n"
        "  ret %r @0\n}\nlocs {\n  @0 = unknown\n}\n"
    )
    var dir = fresh_dir("c-arguments")
    var assembly = String(dir, "/module.s")
    var source = String(dir, "/host.c")
    var host = String(dir, "/host")
    var p = compile(module(text))
    # Seed the unspecified upper bits without relying on what a C compiler
    # happens to put there. The C callee observes the actual widened values.
    p.module += """\n.text
.globl testForward
testForward:
    movl $0x5a5a0080, %edi
    movl $0x5a5a8001, %esi
    movl $0x5a5a00ff, %edx
    jmp forward
"""
    write_file(assembly, p.module)
    write_file(
        source,
        """extern int testForward(void);
int checkArgs(int s, unsigned z, unsigned b, int n, int a,
              unsigned c, int d, unsigned e) {
    return s == -128 && z == 128 && b == 1 && n == -1 &&
           a == -32767 && c == 32769 && d == -32767 && e == 128;
}
int main(void) { return !testForward(); }
""",
    )
    var linked = run("gcc", ["-o", host, source, assembly])
    assert_equal(linked.status, 0, linked.stderr)
    var observed = run(host, [])
    assert_equal(observed.status, 0, observed.stderr)


def test_a_program_linked_with_the_c_library_reports_its_memory() raises:
    """The table of globals is a weak reference of the entry file, which a
    dynamically linked program without globals resolves to none."""
    var exe = greet_in_c("memory", GREET_IN_C)
    var out = run(exe, ["--memory", "@greet", "41"])
    assert_equal(
        report(out),
        report(Ran(0, 'C got 41\n{"values":["42"],"memory":[]}\n', "")),
    )


def test_a_program_linked_with_the_c_library_reports_its_globals() raises:
    """With globals, the table that the module defines resolves the entry
    file's weak reference in a dynamically linked program too. The runtime
    calls libc's fflush even when the module defines its own private fflush."""
    var text = (
        "global @g() size(2) align(2) units(7, 9) {\n}\n\nfunc @fflush() -> i32"
        " {\n^entry:\n  %c: i32 = const 3 @0\n  ret %c @0\n}\n\nlocs {\n  @0 ="
        " unknown\n}\n"
    )
    var program = compile(module(text))
    program.module += "\t.text\nfunk_test_calls_c:\n\tjmp\tputs\n"
    var exe = fresh("memory-globals")
    _ = built_program(program, exe)
    assert_true(holds(exe, LOADER))
    var out = run(exe, ["--memory", "@fflush"])
    assert_equal(String(out.status, "|", out.stderr), "0|", out.stdout)
    var prefix = (
        '{"values":["3"],"memory":[{"global":"@g","memory":0,"address":"'
    )
    var suffix = '","units":"0709"}]}\n'
    assert_true(
        out.stdout.startswith(prefix) and out.stdout.endswith(suffix),
        out.stdout,
    )
    var entry = String(
        out.stdout[
            byte = prefix.byte_length() : out.stdout.byte_length()
            - suffix.byte_length()
        ]
    )
    assert_equal(Int(entry) % 2, 0, out.stdout)


def test_a_bad_command_line_still_exits_with_2() raises:
    var exe = greet_in_c("usage", GREET_IN_C)
    var out = run(exe, ["@greet"])
    assert_equal(
        report(out),
        report(Ran(2, "", String(exe, ": @greet takes 1 arguments, not 0\n"))),
    )


def test_output_that_the_c_library_cannot_write_exits_with_2() raises:
    var exe = greet_in_c("full", GREET_TO_FULL)
    var out = run(exe, ["@greet", "1"])
    assert_equal(report(out), report(Ran(2, "", "")))


def test_a_program_that_needs_nothing_else_stays_static() raises:
    var exe = fresh("static")
    var program = compile(module(GREET))
    assert_false(".Lfunk_libc, 1" in program.entry)
    _ = built(module(GREET), exe)
    assert_false(holds(exe, LOADER))
    var out = run(exe, ["@greet", "41"])
    assert_equal(report(out), report(Ran(0, '{"values":["41"]}\n', "")))


def test_a_symbol_that_no_library_defines_is_a_link_error() raises:
    var program = compile(module(GREET))
    program.module = String(GREET_IN_C).replace(
        "printf", "funk_no_such_function"
    )
    var exe = fresh("missing")
    try:
        _ = build_program(program, exe)
    except err:
        match err:
            case .tool(said):
                assert_true("funk_no_such_function" in said, said)
                return
            case _:
                raise Error("not a tool error")
    raise Error("a program that calls a missing function was built")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
