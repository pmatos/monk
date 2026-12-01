"""`monk build`: its outputs and its reports
(`docs/decisions/rust-ir-and-tools-monk.md#monk-build`). The first half of
the port of funk's `crates/funk/tests/build.rs`;
`test_monk_build_b.mojo` has the rest: its command line, its tools and its
paths.
"""

from std.os.path import exists
from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_common import expect, try_build
from monk_run import DEAD, SEVEN, dir, monk

comptime ODD = (
    "func @odd(%a: i7) -> i7 {\n^entry:\n  %c: i33 = const 1 @1\n  %w: i256 ="
    ' const 2 @2\n  ret %a @3\n}\n\nlocs {\n  @1 = "w.c":1:1 to 1:5\n  @2 ='
    ' name("wide")\n  @3 = unknown\n}\n'
)
"""A function with a parameter of `i7`, a value of `i33` and one of
`i256`."""

comptime WIDE_DIV = (
    "func @q(%a: i128, %b: i128) -> i128 {\n^entry:\n  %q: i128 = sdiv %a, %b"
    " @1\n  %u: i128 = udiv %a, %b @1\n  %r: i128 = srem %a, %b @1\n  %m:"
    " i128 = urem %a, %b @1\n  %x: i128 = xor %q, %u @1\n  %y: i128 = xor %r,"
    " %m @1\n  %z: i128 = xor %x, %y @1\n  ret %z @1\n}\n\nlocs {\n  @1 ="
    " unknown\n}\n"
)
"""A function that divides at `i128` with each op of division, and returns
the four results combined by `xor`."""

comptime PAIR = (
    "func @pair(%x: i8) -> i8, i8 {\n^entry:\n  ret %x, %x @4\n}\n\nlocs {\n "
    ' @4 = "p.c":2:3 to 2:12\n}\n'
)
"""A function with two results."""

comptime LOWERS = (
    "the x86-64 backend lowers i1, i8, i16, i32, i64, i128, f32, f64 and"
    " pointers"
)


def nothing_written(exe: String) -> Bool:
    """Whether neither the executable nor the object file exists."""
    return not exists(exe) and not exists(String(exe, ".o"))


def read_bytes(path: String) raises -> List[Byte]:
    with open(path, "r") as f:
        return f.read_bytes()


def has(data: List[Byte], s: String) -> Bool:
    """Whether `data` holds the bytes of `s`."""
    var needle = s.as_bytes()
    var n = len(needle)
    for i in range(len(data) - n + 1):
        var found = True
        for j in range(n):
            if data[i + j] != needle[j]:
                found = False
                break
        if found:
            return True
    return False


def test_build_writes_an_object_file_and_an_executable() raises:
    var built = try_build("seven", SEVEN, ["--json"])
    var ran = built[0].copy()
    var exe = built[1]
    var src = built[2]
    assert_equal(ran.status, 0, ran.stderr)
    assert_equal(
        ran.stdout,
        String(
            '{"file":"',
            src,
            '","verdict":"accepted","diagnostics":[],"object":"',
            exe,
            '.o","executable":"',
            exe,
            '"}\n',
        ),
    )
    var object = read_bytes(String(exe, ".o"))
    var executable = read_bytes(exe)
    # ELF, 64-bit, little-endian; a relocatable object and an executable.
    var magic: List[Byte] = [0x7F, 0x45, 0x4C, 0x46, 0x02, 0x01]
    for i in range(6):
        assert_equal(object[i], magic[i])
    assert_equal(object[16], 1)
    assert_equal(object[17], 0)
    assert_equal(executable[16], 2)
    assert_equal(executable[17], 0)
    assert_true(has(object, "seven\0"))
    assert_false(has(object, "__funk_start"))
    expect(exe, ["@seven"], ["7"])


def test_build_is_silent_on_success_and_reads_standard_input() raises:
    var d = dir("build-stdin")
    var exe = String(d, "/seven")
    var ran = monk(["build", "-o", exe, "-"], SEVEN)
    assert_equal(ran.status, 0)
    assert_equal(ran.stdout, "")
    assert_equal(ran.stderr, "")
    expect(exe, ["@seven"], ["7"])


def test_unsupported_widths_are_reported_at_their_ir_locations() raises:
    var built = try_build("odd", ODD, ["--json"])
    var ran = built[0].copy()
    var exe = built[1]
    var src = built[2]
    assert_equal(ran.status, 1)
    var json = ran.stdout
    assert_true(
        json.startswith(
            String(
                '{"file":"', src, '","verdict":"unsupported","diagnostics":['
            )
        ),
        json,
    )
    var wants: List[String] = [
        String(
            '{"kind":"unsupported","message":"parameter %a: ',
            LOWERS,
            (
                ", not"
                ' i7","func":"odd","block":"entry","op":null,"loc":{"ref":1,"location":"\\"w.c\\":1:1'
            ),
            ' to 1:5"}}',
        ),
        String(
            '{"kind":"unsupported","message":"%c: ',
            LOWERS,
            (
                ", not"
                ' i33","func":"odd","block":"entry","op":0,"loc":{"ref":1,"location":"\\"w.c\\":1:1'
            ),
            ' to 1:5"}}',
        ),
        String(
            '{"kind":"unsupported","message":"%w: ',
            LOWERS,
            (
                ", not"
                ' i256","func":"odd","block":"entry","op":1,"loc":{"ref":2,"location":"name(\\"wide\\")"}}'
            ),
        ),
    ]
    for want in wants:
        assert_true(want in json, String(want, "\nnot in\n", json))
    assert_equal(json.count('"kind"'), 3, json)
    assert_true(nothing_written(exe))
    built = try_build("odd-text", ODD, List[String]())
    ran = built[0].copy()
    src = built[2]
    assert_equal(ran.status, 1)
    assert_true(
        ran.stderr.startswith(
            String(
                src,
                ": unsupported in @odd ^entry: parameter %a: ",
                LOWERS,
                ', not i7 (at @1 = "w.c":1:1 to 1:5)\n',
            )
        )
    )


def tdiv(a: Int128, b: Int128) -> Int128:
    """`a / b` rounded toward zero, as Rust's `/` divides."""
    var q = a // b
    if a % b != 0 and ((a < 0) != (b < 0)):
        q += 1
    return q


def trem(a: Int128, b: Int128) -> Int128:
    """The remainder of `tdiv`, as Rust's `%` gives it."""
    return a - b * tdiv(a, b)


def pow10(n: Int) -> Int128:
    var p = Int128(1)
    for _ in range(n):
        p *= 10
    return p


def test_division_at_i128_builds_with_the_helper_in_the_object_file() raises:
    """Division at `i128` calls the runtime helper, which the object file
    holds (`docs/decisions/x86-64-backend-lowering.md#division-at-i128`),
    and the executable runs it."""
    var built = try_build("wide-div", WIDE_DIV, List[String]())
    var ran = built[0].copy()
    var exe = built[1]
    assert_equal(ran.status, 0, ran.stderr)
    var object = read_bytes(String(exe, ".o"))
    for routine in ["udivmod", "sdiv", "udiv", "srem", "urem"]:
        assert_true(
            has(object, String("__funk_rt_", routine, "128\0")), routine
        )
    var cases: List[Tuple[Int128, Int128]] = [
        (
            Int128(0) - (Int128(1) << 100) - 12345,
            (Int128(1) << 64) + 3,
        ),
        (Int128.max, Int128(-7)),
        (pow10(30) + 7, Int128(0) - pow10(20) - 9),
    ]
    for c in cases:
        var a = c[0]
        var b = c[1]
        var ua = a.cast[DType.uint128]()
        var ub = b.cast[DType.uint128]()
        var z = (
            tdiv(a, b)
            ^ (ua // ub).cast[DType.int128]()
            ^ trem(a, b)
            ^ (ua % ub).cast[DType.int128]()
        )
        expect(exe, ["@q", String(a), String(b)], [String(z)])


def test_a_function_with_several_results_builds_and_prints_each() raises:
    var built = try_build("pair", PAIR, List[String]())
    var ran = built[0].copy()
    assert_equal(ran.status, 0, ran.stderr)
    expect(built[1], ["@pair", "-128"], ["-128", "-128"])


def test_a_result_of_an_unsupported_width_is_reported_at_its_op() raises:
    """A result of a width that the backend does not lower is reported where
    its value is defined, as any value is, once, in a function of several
    results (ADR-2026-10-30-1232)."""
    var koan = (
        String(PAIR)
        .replace("-> i8, i8", "-> i8, i33")
        .replace("ret %x, %x @4", "%w: i33 = sext %x @4\n  ret %x, %w @4")
    )
    var built = try_build("pair-i33", koan, List[String]())
    var ran = built[0].copy()
    assert_equal(ran.status, 1)
    assert_equal(
        ran.stderr,
        String(
            built[2],
            ": unsupported in @pair ^entry op 0: %w: ",
            LOWERS,
            ', not i33 (at @4 = "p.c":2:3 to 2:12)\n',
        ),
    )
    assert_true(nothing_written(built[1]))


def test_build_rejects_what_verify_rejects() raises:
    var built = try_build("dead", DEAD, ["--json"])
    var ran = built[0].copy()
    assert_equal(ran.status, 1)
    assert_true('"verdict":"validation-error"' in ran.stdout)
    assert_true(nothing_written(built[1]))
    var bad = String(SEVEN).replace("const 7", "const 7 7")
    built = try_build("parse", bad, ["--json"])
    ran = built[0].copy()
    assert_equal(ran.status, 1)
    assert_true('"verdict":"parse-error"' in ran.stdout)
    assert_true(nothing_written(built[1]))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
