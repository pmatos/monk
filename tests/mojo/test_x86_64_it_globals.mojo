"""Globals and `globaladdr` as native code (#49 stage 3,
`docs/decisions/x86-64-backend-lowering-memory.md#globals`): each global
of the module's own table goes to `.rodata`, `.data` or `.bss` with its
alignment, an `addr` piece is a `.quad` relocation, and `globaladdr` is a
`leaq` relative to `%rip`. The port of funk's
`crates/funk-x86-64/tests/globals.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.ir.module import Module
from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.program import compile
from common import parse_ok
from x86_64_common import compiled, shown
from x86_64_run import built, fresh_dir, run as run_exe

comptime GLOBALS = """global @msg() size(8) align(1) const units(104, 105, 0) {
}

global @table() size(32) align(8) addr(@msg) addr(@msg, 1) addr(@counter) {
}

global @counter() size(4) align(4) {
}

global @page() size(16) align(4096) export units(1) zeros(3) units(2) {
}

func @msg_unit(%i: i64) -> i8 {
^entry:
  %m: ptr = globaladdr @msg @0
  %p: ptr = ptradd %m, %i @0
  %v: i8 = load nonatomic %p @0
  ret %v @0
}

func @follow(%i: i64) -> i8 {
^entry:
  %t: ptr = globaladdr @table @0
  %k: i64 = const 8 @0
  %o: i64 = mul %i, %k @0
  %e: ptr = ptradd %t, %o @0
  %p: ptr = load nonatomic %e @0
  %v: i8 = load nonatomic %p @0
  ret %v @0
}

func @bump(%x: i32) -> i32 {
^entry:
  %t: ptr = globaladdr @table @0
  %k: i64 = const 16 @0
  %e: ptr = ptradd %t, %k @0
  %c: ptr = load nonatomic %e @0
  %v: i32 = load nonatomic %c @0
  %s: i32 = add %v, %x @0
  store nonatomic %s, %c @0
  %d: ptr = globaladdr @counter @0
  %r: i32 = load nonatomic %d @0
  ret %r @0
}

func @page_unit(%i: i64) -> i8 {
^entry:
  %g: ptr = globaladdr @page @0
  %p: ptr = ptradd %g, %i @0
  %v: i8 = load nonatomic %p @0
  ret %v @0
}

func @page_misalignment() -> i64 {
^entry:
  %g: ptr = globaladdr @page @0
  %a: i64 = ptr_expose %g @0
  %k: i64 = const 4096 @0
  %r: i64 = urem %a, %k @0
  ret %r @0
}

func @write_msg(%x: i8) {
^entry:
  %m: ptr = globaladdr @msg @0
  store nonatomic %x, %m @0
  ret @0
}

locs {
  @0 = unknown
}
"""
"""A module of four globals, of each kind of section, and functions that
read and write them through `globaladdr`."""

comptime F_ONE = (
    "func @f() -> i8 {\n^entry:\n  %c: i8 = const 1 @0\n  ret %c @0\n}"
)
"""A function that returns 1 and touches no global."""


def module(text: String) raises -> Module:
    """The core module of `text`."""
    return parse_ok(text)


def with_locs(items: String) -> String:
    """`items` followed by the location table."""
    return String(items, "\n\nlocs {\n  @0 = unknown\n}\n")


def fresh(name: String) raises -> String:
    """A path for an executable named `name` in a fresh, empty
    directory."""
    return String(fresh_dir(String("globals-", name)), "/", name)


def run(exe: String, func: String, args: List[String]) raises -> String:
    """The value that `exe` prints for `func` on `args`."""
    var argv: List[String] = [func]
    argv.extend(args.copy())
    var out = run_exe(exe, argv)
    var shown_run = String(
        func,
        " ",
        " ".join(args),
        ": ",
        out.status,
        "|",
        out.stdout,
        "|",
        out.stderr,
    )
    assert_equal(out.status, 0, shown_run)
    var text = out.stdout
    var prefix = '{"values":["'
    var suffix = '"]}\n'
    if not text.startswith(prefix) or not text.endswith(suffix):
        raise Error(text)
    return String(
        text[
            byte = prefix.byte_length() : text.byte_length()
            - suffix.byte_length()
        ]
    )


def symbols(object: String) raises -> List[String]:
    """Each symbol that the object file `object` defines, with the letter of
    its kind as GNU `nm` lists it: `r`, `d` or `b` for read-only data,
    data or `.bss`, upper case when the symbol is global. Each is written
    as the name, a space and the letter."""
    var out = run_exe("nm", ["--defined-only", "--format=posix", object])
    assert_equal(out.status, 0, out.stderr)
    var syms = List[String]()
    for line in out.stdout.splitlines():
        var w = line.split()
        if len(w) < 2 or w[1].byte_length() == 0:
            continue
        syms.append(String(w[0], " ", w[1][byte=0]))
    return syms^


def check_value(
    exe: String, func: String, args: List[String], want: String
) raises:
    """Checks that `exe` prints `want` for `func` on `args`."""
    assert_equal(run(exe, func, args), want, String(func, " ", " ".join(args)))


def test_globals_hold_their_initializers_and_their_addresses_reach_them() raises:
    var exe = fresh("runs")
    var outputs = built(module(GLOBALS), exe)
    check_value(exe, "@msg_unit", ["0"], "104")
    check_value(exe, "@msg_unit", ["1"], "105")
    check_value(exe, "@msg_unit", ["2"], "0")
    check_value(exe, "@msg_unit", ["7"], "0")
    check_value(exe, "@follow", ["0"], "104")
    check_value(exe, "@follow", ["1"], "105")
    check_value(exe, "@follow", ["2"], "0")
    check_value(exe, "@bump", ["5"], "5")
    check_value(exe, "@page_unit", ["0"], "1")
    check_value(exe, "@page_unit", ["3"], "0")
    check_value(exe, "@page_unit", ["4"], "2")
    check_value(exe, "@page_unit", ["15"], "0")
    check_value(exe, "@page_misalignment", List[String](), "0")
    var syms = List[String]()
    for s in symbols(outputs.object):
        var name = String(s.split(" ")[0])
        if (
            name == "msg"
            or name == "table"
            or name == "counter"
            or name == "page"
        ):
            syms.append(s)
    sort(syms)
    var want: List[String] = ["counter b", "msg r", "page D", "table d"]
    assert_equal(syms, want)


def test_a_store_to_a_constant_global_faults() raises:
    var exe = fresh("rodata")
    _ = built(module(GLOBALS), exe)
    var out = run_exe(exe, ["@write_msg", "1"])
    var shown_run = String(out.status, "|", out.stdout, "|", out.stderr)
    assert_equal(out.status, 139, shown_run)
    assert_equal(out.stdout, "", shown_run)


def test_a_module_without_globals_has_no_data() raises:
    var text = with_locs(F_ONE)
    var asm = compiled(module(text)).module
    for s in [".data", ".bss", ".rodata", ".quad"]:
        assert_false(s in asm, String(s, "\n", asm))


def test_an_address_piece_is_a_relocation_with_its_offset_wrapped() raises:
    var text = with_locs(
        "global @a() size(1) align(1) units(9) {\n}\n\nglobal @b() size(16)"
        " align(8) const addr(@a, 18446744073709551615) addr(@b, 8) {\n}"
    )
    var asm = compiled(module(text)).module
    assert_true("\t.quad\ta+18446744073709551615\n" in asm, asm)
    assert_true("\t.quad\tb+8\n" in asm, asm)
    var exe = fresh("wrapped")
    _ = built(module(text), exe)


def compile_err(items: String) raises -> List[Diagnostic]:
    """The diagnostics that `compile` raises for the module of `items`, or
    fails the test if it lowers that module."""
    var m = module(with_locs(items))
    try:
        _ = compile(m)
    except ds:
        return ds^
    raise Error(String(items, " compiled"))


def reported_at(items: String, global_: String, why: String) raises:
    """Checks that `compile` rejects the module of `items` with a
    diagnostic at the global `global_` whose message holds `why`."""
    var ds = compile_err(items)
    var found = False
    for d in ds:
        if d.func == Optional[String](global_) and why in d.message:
            found = True
    assert_true(found, String(items, ": ", shown(ds)))


def test_a_global_the_backend_cannot_place_is_reported_at_the_global() raises:
    reported_at(
        (
            "layout memory(1, unit(16), pointer(32), little)\n\n"
            "global @w() memory(1) size(2) align(2) units(1) {\n}"
        ),
        "w",
        "memory 1 of 16-bit units",
    )
    reported_at(
        (
            "layout memory(1, unit(8), pointer(32), little)\n\n"
            "global @n() memory(1) size(4) align(4) {\n}\n\n"
            "global @p() size(4) align(4) addr(@n) {\n}"
        ),
        "p",
        "a pointer of memory 1",
    )
    reported_at(
        (
            "layout memory(0, unit(8), pointer(32), little), "
            "memory(1, unit(8), pointer(64), little)\n\n"
            "global @p() memory(1) size(4) align(4) addr(@f) {\n}\n\n"
            + F_ONE
        ),
        "p",
        "a pointer of memory 0",
    )
    reported_at(
        "global @big() size(1073741825) align(1) {\n}",
        "big",
        "at most 2^30 bytes",
    )
    reported_at(
        (
            "global @a() size(1073741824) align(1) {\n}\n\n"
            "global @b() size(1) align(1) {\n}"
        ),
        "b",
        "at most 2^30 bytes",
    )


def test_empty_globals_and_pieces_build() raises:
    """`as` warns on `.zero 0`, and a build fails on any warning, so a
    global of size 0 and a `zeros(0)` piece write no `.zero`."""
    var text = with_locs(
        "global @none() size(0) align(1) {\n}\n\n"
        "global @some() size(2) align(1) units(1) zeros(0) units(2) {\n}\n\n"
        "global @tail() size(1) align(1) const zeros(0) {\n}\n\n"
        "func @f() -> i8 {\n^entry:\n  %g: ptr = globaladdr @some @0\n  "
        "%v: i8 = load nonatomic %g @0\n  ret %v @0\n}"
    )
    var asm = compiled(module(text)).module
    assert_false(".zero\t0" in asm, asm)
    var exe = fresh("empty")
    _ = built(module(text), exe)
    assert_equal(run(exe, "@f", List[String]()), "1")


def test_a_nested_module_s_globals_are_left_out() raises:
    var text = with_locs(
        "module @dev() {\n  global @cell() size(4) align(4) units(1) {\n "
        " }\n\n}\n\n"
        + F_ONE
    )
    var asm = compiled(module(text)).module
    assert_false("cell" in asm, asm)


def output(exe: String, args: List[String]) raises -> Tuple[Int, String]:
    """What `exe` prints for `args`: its exit status and standard
    output."""
    var out = run_exe(exe, args)
    assert_equal(
        out.stderr,
        "",
        String(" ".join(args), ": ", out.status, "|", out.stdout),
    )
    return (out.status, out.stdout)


def report(status: Int, stdout: String) -> String:
    """An exit status and standard output, as one string to compare."""
    return String(status, "|", stdout)


def le(a: UInt64) -> String:
    """The bytes of `a` in little-endian order, each as two lower-case hex
    digits."""
    var digits = "0123456789abcdef"
    var out = String()
    var v = a
    for _ in range(8):
        var b = Int(v & 0xFF)
        out += String(digits[byte=b >> 4], digits[byte=b & 15])
        v >>= 8
    return out^


def test_memory_reports_every_global_after_the_values() raises:
    """`--memory` adds every global, its address and its units, after the
    values; without it, the line is as it always was
    (`docs/decisions/x86-64-backend-executable.md#reporting-memory`)."""
    var exe = fresh("memory")
    _ = built(module(GLOBALS), exe)
    var plain = output(exe, ["@bump", "5"])
    assert_equal(report(plain[0], plain[1]), report(0, '{"values":["5"]}\n'))
    var with_memory = output(exe, ["--memory", "@bump", "5"])
    assert_equal(with_memory[0], 0)
    var text = with_memory[1]
    var prefix = '{"values":["5"],"memory":['
    var suffix = "]}\n"
    if not text.startswith(prefix) or not text.endswith(suffix):
        raise Error(text)
    var rest = String(
        text[
            byte = prefix.byte_length() : text.byte_length()
            - suffix.byte_length()
        ]
    )
    var names: List[String] = ["@msg", "@table", "@counter", "@page"]
    var addresses = List[UInt64]()
    var units = List[String]()
    var entries = rest.split("},")
    assert_equal(len(entries), 4, rest)
    for i in range(len(entries)):
        var entry = String(entries[i])
        var head = String('{"global":"', names[i], '","memory":0,"address":"')
        if not entry.startswith(head):
            raise Error(entry)
        var after = String(entry[byte = head.byte_length() :])
        entry = after^
        var sep = '","units":"'
        guard case .Some(at) = entry.find(sep) else:
            raise Error(entry)
        addresses.append(UInt64(Int(String(entry[byte=0:at]))))
        var tail = String(entry[byte = at + sep.byte_length() :])
        while tail.endswith("}"):
            var shorter = String(tail[byte = 0 : tail.byte_length() - 1])
            tail = shorter^
        while tail.endswith('"'):
            var shorter = String(tail[byte = 0 : tail.byte_length() - 1])
            tail = shorter^
        units.append(tail^)
    var msg = addresses[0]
    var table = addresses[1]
    var counter = addresses[2]
    var page = addresses[3]
    assert_equal(page % 4096, 0)
    var want: List[String] = [
        "6869000000000000",
        String(le(msg), le(msg + 1), le(counter), le(0)),
        "05000000",
        "01000000020000000000000000000000",
    ]
    assert_equal(units, want)
    assert_true(table % 8 == 0 and counter % 4 == 0)


def test_a_run_of_sixteen_zeros_or_more_is_written_as_zeros() raises:
    var text = with_locs(
        'global @"a \\"b\\\\"() size(40) align(1) units(1) zeros(15) units(2)'
        " {\n}\n\n"
        + F_ONE
    )
    var exe = fresh("zeros")
    _ = built(module(text), exe)
    var out = output(exe, ["--memory", "@f"])[1]
    var units = String("01", "00" * 15, "02zeros(23)")
    assert_true(
        out.startswith(
            '{"values":["1"],"memory":[{"global":"@\\"a \\\\\\"b\\\\\\\\\\"",'
        ),
        out,
    )
    assert_true(out.endswith(String('"units":"', units, '"}]}\n')), out)


def test_a_module_without_globals_reports_none() raises:
    var text = with_locs(F_ONE)
    var exe = fresh("none")
    _ = built(module(text), exe)
    var out = output(exe, ["--memory", "@f"])
    assert_equal(
        report(out[0], out[1]), report(0, '{"values":["1"],"memory":[]}\n')
    )
    var bare = run_exe(exe, ["--memory"])
    assert_equal(bare.status, 2)
    assert_equal(bare.stdout, "")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
