"""`memcpy`, `memmove` and `memset` run as calls of monk's own routines,
which the module's object file carries, so a program that uses them stays
static, and one that also links the host's C library links with no clash
(`docs/decisions/x86-64-backend-lowering-memory.md#copies-moves-and-sets`).
The port of funk's `crates/funk-x86-64/tests/memops.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.ir.module import Module
from monk_x86_64.program import compile
from common import parse_ok
from x86_64_run import built, built_program, fresh_dir, holds, run

comptime COPIES = (
    "func @move(%v: i64, %k: i64, %n: i64) -> i64 {\n"
    "^entry:\n"
    "  %p: ptr = alloca stack i8 16 @0\n"
    "  store nonatomic %v, %p @0\n"
    "  %zero: i64 = const 0 @0\n"
    "  %eight: i64 = const 8 @0\n"
    "  %h: ptr = ptradd %p, %eight @0\n"
    "  store nonatomic %zero, %h @0\n"
    "  %q: ptr = ptradd %p, %k @0\n"
    "  memmove nonatomic %q, %p, %n @0\n"
    "  %w: i64 = load nonatomic %q @0\n"
    "  ret %w @0\n"
    "}\n"
    "\n"
    "func @back(%v: i64, %n: i64) -> i64 {\n"
    "^entry:\n"
    "  %p: ptr = alloca stack i8 16 @0\n"
    "  %one: i64 = const 1 @0\n"
    "  %q: ptr = ptradd %p, %one @0\n"
    "  store nonatomic %v, %q @0\n"
    "  memmove nonatomic %p, %q, %n @0\n"
    "  %w: i64 = load nonatomic %p @0\n"
    "  ret %w @0\n"
    "}\n"
    "\n"
    "func export @copy(%v: i64, %n: i16) -> i64 {\n"
    "^entry:\n"
    "  %p: ptr = alloca stack i64 2 @0\n"
    "  store nonatomic %v, %p @0\n"
    "  %eight: i64 = const 8 @0\n"
    "  %q: ptr = ptradd %p, %eight @0\n"
    "  %zero: i64 = const 0 @0\n"
    "  store nonatomic %zero, %q @0\n"
    "  memcpy nonatomic %q, %p, %n @0\n"
    "  memcpy nonatomic %p, %p, %n @0\n"
    "  %w: i64 = load nonatomic %q @0\n"
    "  ret %w @0\n"
    "}\n"
    "\n"
    "func @set(%v: i8, %n: i128) -> i64 {\n"
    "^entry:\n"
    "  %p: ptr = alloca stack i64 @0\n"
    "  %x: i64 = const -1 @0\n"
    "  store nonatomic %x, %p @0\n"
    "  memset nonatomic %p, %v, %n @0\n"
    "  %w: i64 = load nonatomic %p @0\n"
    "  ret %w @0\n"
    "}\n"
    "\n"
    "locs {\n"
    "  @0 = unknown\n"
    "}\n"
)
"""Moves, copies and sets of a few bytes on the stack."""

comptime CALLS_LIBC = (
    "\t.text\n"
    "\t.globl\tfunk_test_libc\n"
    "\t.type\tfunk_test_libc, @function\n"
    "funk_test_libc:\n"
    "\tcall\tmemcpy\n"
    "\tcall\tmemset\n"
    "\tret\n"
)
"""A function that the module's object file links in from the host's C
library: `memcpy` and `memset`, which share names with koan's ops. The
module's text already ends with the note on the stack."""

comptime LOADER = "ld-linux-x86-64.so.2"
"""The dynamic loader's path, which only an executable that it loads
holds."""


def module() raises -> Module:
    """The module of `COPIES`."""
    return parse_ok(COPIES)


def fresh(name: String) raises -> String:
    """A path for an executable named `name` in a fresh, empty
    directory."""
    return String(fresh_dir(String("memops-", name)), "/", name)


def run_value(exe: String, func: String, args: List[String]) raises -> String:
    """The value that `exe` prints for `func` on `args`."""
    var argv: List[String] = [func]
    argv.extend(args.copy())
    var ran = run(exe, argv)
    assert_equal(ran.status, 0, String(func, " ", ran.stderr))
    var prefix = '{"values":["'
    var suffix = '"]}\n'
    assert_true(
        ran.stdout.startswith(prefix) and ran.stdout.endswith(suffix),
        ran.stdout,
    )
    return String(
        ran.stdout[
            byte = prefix.byte_length() : ran.stdout.byte_length()
            - suffix.byte_length()
        ]
    )


def check(exe: String, func: String, args: List[String], want: String) raises:
    """Checks that `exe` prints `want` for `func` on `args`."""
    assert_equal(run_value(exe, func, args), want, func)


def check_runs(exe: String) raises:
    """Every run of the module's functions, and what each gives: moves whose
    ranges overlap, forwards and backwards, take what the source held
    before they began; a copy onto its own range leaves it; a set writes
    its byte; and a length of 0 does nothing."""
    var v = "578437695752307201"  # 0x0807060504030201
    check(exe, "@move", [v, "1", "8"], v)
    check(exe, "@move", [v, "3", "8"], v)
    check(exe, "@move", [v, "1", "0"], "2259522249032450")
    check(exe, "@move", [v, "0", "8"], v)
    check(exe, "@back", [v, "8"], v)
    check(exe, "@back", [v, "1"], "506097522914230529")
    check(exe, "@copy", [v, "8"], v)
    check(exe, "@copy", [v, "3"], "197121")
    check(exe, "@copy", [v, "0"], "0")
    check(exe, "@set", ["1", "8"], "72340172838076673")
    check(exe, "@set", ["0", "3"], "-16777216")
    check(exe, "@set", ["7", "0"], "-1")


def test_a_program_that_copies_moves_and_sets_stays_static_and_runs() raises:
    var exe = fresh("static")
    _ = built(module(), exe)
    assert_false(holds(exe, LOADER))
    check_runs(exe)


def globals(object: String) raises -> List[String]:
    """The global symbols that the object file `object` defines, as GNU
    `nm` lists them."""
    var ran = run(
        "nm", ["-g", "--defined-only", "--format=just-symbols", object]
    )
    assert_equal(ran.status, 0, ran.stderr)
    var out = List[String]()
    for line in ran.stdout.splitlines():
        out.append(String(line))
    return out^


def test_funk_s_routines_link_beside_the_c_library_s() raises:
    """A global `memcpy` of the module would interpose on glibc's with no
    link error, so the object file is checked for one: it defines only the
    exported function and the hand-written one. The other functions and
    the runtime routines stay local."""
    var program = compile(module())
    program.module += CALLS_LIBC
    var exe = fresh("libc")
    var outputs = built_program(program, exe)
    assert_true(holds(exe, LOADER))
    var defined = globals(outputs.object)
    sort(defined)
    var want: List[String] = ["copy", "funk_test_libc"]
    assert_equal(defined, want)
    check_runs(exe)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
