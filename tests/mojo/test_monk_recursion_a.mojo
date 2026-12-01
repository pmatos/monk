"""The stack of a recursive run
(`docs/decisions/x86-64-backend-executable.md#the-runs-stack`): it follows
the process's stack limit, `ulimit -s`, as a C or Rust program's does, so
recursion goes as deep as that limit allows, and a run that outgrows its
stack says so in one line, with exit status 2. The first half of the port
of funk's `crates/funk/tests/recursion.rs`: runs that never end;
`test_monk_recursion_b.mojo` has the rest.

A run whose outcome depends on `ulimit -s` sets it for its own process,
through `sh`, since the limit that the tests inherit differs from machine
to machine; the tests' own process keeps its limit. Raising it, to 64 MiB
or to `unlimited`, needs a hard limit at least that high, as Linux gives by
default. Every run of a recursive function is made under `ulimit -v`, a
limit on the address space a process maps, and some also under
`ulimit -d`, a limit on its data. Under `ulimit -s unlimited` alone a
recursive run's stack would be as large as the machine's memory and swap,
and a run that recursed without end, which a regression could make of any
run here, would use them all before it reached the end.
"""

from std.testing import TestSuite, assert_equal, assert_true
from std.time import perf_counter_ns

from monk_common import build, write_executable
from monk_common_a import (
    DEFAULT_BYTES,
    LIMIT,
    default_limits,
    ran_out,
    recursive,
    returned,
    run_limited,
    run_under,
    unlimited,
)
from monk_run import dir, run_sh, write_file


def names() -> List[String]:
    return ["@forever", "@ping", "@pong", "@outer", '@"for ever"']


def test_a_run_that_recurses_without_end_reports_that_it_ran_out_of_stack() raises:
    """Under the default stack limit, a run that recurses without end gets
    8 MiB of stack, as a C or Rust program does, and reports at once that it
    ran out of exactly that."""
    var exe = build("recursion-forever", recursive())
    var program = exe
    for name in names():
        var start = perf_counter_ns()
        var ran = run_under(default_limits(), exe, [name, "0"])
        assert_true(perf_counter_ns() - start < 10_000_000_000, name)
        assert_equal(ran_out(ran, program, name), DEFAULT_BYTES, name)


def test_with_no_stack_limit_a_data_limit_bounds_a_recursive_run() raises:
    """With no stack limit, a recursive run asks for memory and swap, and
    the runtime halves that until the kernel grants it, so under a data
    limit each run's stack is more than a quarter of the limit, and less
    than all."""
    var exe = build("recursion-unlimited", recursive())
    var program = exe
    var limits: List[String] = [
        unlimited()[0],
        String("-d ", LIMIT),
        String("-v ", LIMIT + 16 * 1024),
    ]
    var limit = LIMIT * 1024
    for name in names():
        var bytes = ran_out(run_under(limits, exe, [name, "0"]), program, name)
        assert_true(
            bytes % 4096 == 0 and bytes > limit // 4 and bytes < limit,
            String(bytes),
        )
    returned(run_under(limits, exe, ["@count", "200000"]), "200000")
    var small: List[String] = [unlimited()[0], "-d 1024", "-v 17408"]
    returned(run_under(small, exe, ["@count", "1000"]), "1000")


def test_the_report_shows_control_bytes_in_the_program_s_path_escaped() raises:
    """The program's path, which the report starts with, shows each control
    byte as `\\xHH`, as every other report does
    (`docs/decisions/x86-64-backend-executable.md#running-one-function`)."""
    var exe = build("recursion-path", recursive())
    guard case .Some(at) = exe.rfind("/") else:
        raise Error("a path with a directory: ", exe)
    var odd = String(exe[byte=0:at], "/ever\nmore")
    with open(exe, "r") as f:
        write_executable(odd, f.read_bytes())
    var shown = odd.replace("\n", "\\x0a")
    _ = ran_out(run_limited(LIMIT, odd, ["@forever", "0"]), shown, "@forever")


comptime BLOCKING = (
    "\t.globl\t_start\n_start:\n\tmovl\t$14, %eax\t\t#"
    " rt_sigprocmask\n\txorl\t%edi, %edi\t\t# SIG_BLOCK\n\tleaq\tsegv(%rip),"
    " %rsi\n\txorl\t%edx, %edx\n\tmovl\t$8, %r10d\n\tsyscall\n\tmovq\t(%rsp),"
    " %rcx\t\t# argc\n\tmovq\t16(%rsp), %rdi\t\t# argv[1], the"
    " command\n\tleaq\t16(%rsp), %rsi\t\t# its"
    " arguments\n\tleaq\t16(%rsp,%rcx,8), %rdx\t# the"
    " environment\n\tmovl\t$59, %eax\t\t#"
    " execve\n\tsyscall\n\tmovl\t$127, %edi\n\tmovl\t$60, %eax\t\t#"
    " exit\n\tsyscall\n\t.section\t.rodata\nsegv:\t.quad\t1 <<"
    ' 10\n\t.section\t.note.GNU-stack,"",@progbits\n'
)
"""A launcher that blocks SIGSEGV and then runs its arguments as a command.
It is a static executable of its own because Rust's `Command` unblocks
every signal in the child; a blocked signal stays blocked across execve."""


def test_a_run_that_starts_with_sigsegv_blocked_still_reports_it_ran_out() raises:
    """A parent can leave SIGSEGV blocked when it runs the program. The
    runtime unblocks it, so a run that outgrows its stack still says so."""
    var exe = build("recursion-blocked", recursive())
    var at = dir("recursion-blocking")
    var source = String(at, "/b.s")
    var object = String(at, "/b.o")
    var launcher = String(at, "/b")
    write_file(source, BLOCKING)
    var ran = run_sh('exec as --64 -o "$1" "$2"', [object, source])
    assert_equal(ran.status, 0, ran.stderr)
    ran = run_sh(
        'exec ld -m elf_x86_64 -static -o "$1" "$2"', [launcher, object]
    )
    assert_equal(ran.status, 0, ran.stderr)
    var program = exe
    ran = run_limited(LIMIT, launcher, [program, "@forever", "0"])
    _ = ran_out(ran, program, "@forever")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
