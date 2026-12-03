"""Helpers shared by the tests of the `monk` executable that build koan
modules and run what they build: the rest of funk's
`crates/funk/tests/common/mod.rs`, from `module` on, beside `monk_run`.

Every file goes through monk_run's `write_file` and `read_text`, which use
the standard library's `open`. A test that uses these helpers may not also
call `monk_x86_64.files`, `x86_64_run` or an in-process build, whose libc
`open` clashes with the standard library's.
"""

from std.testing import assert_equal, assert_true

from monk_run import Ran, dir, monk, quote, run_sh, shell, tmp_root, write_file


def module(funcs: List[String]) -> String:
    """A module whose functions are `funcs`, each with its ops at `@0`."""
    var text = String()
    for f in funcs:
        text += f
        text += "\n"
    return text + "locs {\n  @0 = unknown\n}\n"


def func(
    name: String,
    params: String,
    results: String,
    ops: List[String],
    exported: Bool = False,
) -> String:
    """The text of `func @name(params) -> results` with one block of `ops`."""
    var arrow = String()
    if results != "":
        arrow = String(" -> ", results)
    var head = "func export @" if exported else "func @"
    var text = String(head, name, "(", params, ")", arrow, " {\n^entry:\n")
    for op in ops:
        text += String("  ", op, " @0\n")
    return text + "}\n"


def try_build(
    name: String, koan: String, extra: List[String]
) raises -> Tuple[Ran, String, String]:
    """Writes the module `koan` to a fresh directory named after `name` and
    runs `monk build` on it with the options `extra`. Returns the output,
    the executable's path and the source's."""
    var d = dir(String("build-", name))
    var src = String(d, "/", name, ".koan")
    write_file(src, koan)
    var exe = String(d, "/", name)
    var args: List[String] = ["build"]
    args.extend(extra.copy())
    args.extend(List[String](["-o", exe, src]))
    return (monk(args), exe, src)


def build(name: String, koan: String) raises -> String:
    """Builds the module `koan` as `try_build` does, and returns the
    executable's path. Raises if the build fails."""
    var built = try_build(name, koan, List[String]())
    var ran = built[0].copy()
    assert_equal(ran.status, 0, String(ran.stdout, ran.stderr))
    return built[1]


def run(exe: String, args: List[String]) raises -> Ran:
    """Runs a built executable with `args`."""
    var argv: List[String] = [exe]
    argv.extend(args.copy())
    return run_sh('exec "$@"', argv)


def run_func(exe: String, name: String) raises -> String:
    """Runs `@name` of a built executable, checks that it exits with 0, and
    gives what it wrote."""
    var ran = run(exe, [String("@", name)])
    assert_equal(ran.status, 0, String(ran.stdout, ran.stderr))
    return ran.stdout


def returning(
    name: String, var body: List[String], ty: String, n: Int
) -> String:
    """A function `@name` of no parameters that runs `body` and returns
    `%r0`, `%r1` and so on: `n` values of type `ty`."""
    var results = List[String]()
    var types = List[String]()
    for i in range(n):
        results.append(String("%r", i))
        types.append(ty)
    body.append(String("ret ", String(", ").join(results)))
    return func(name, "", String(", ").join(types), body)


def strip_prefix(s: StringSpan, prefix: StringSpan) -> Optional[String]:
    """`s` without `prefix`, or nothing if it does not start with it."""
    if not s.startswith(prefix):
        return None
    return String(s[byte = prefix.byte_length() : s.byte_length()])


def strip_suffix(s: StringSpan, suffix: StringSpan) -> Optional[String]:
    """`s` without `suffix`, or nothing if it does not end with it."""
    if not s.endswith(suffix):
        return None
    return String(s[byte = 0 : s.byte_length() - suffix.byte_length()])


def json_values(stdout: String) raises -> List[String]:
    """Each value of the JSON line of values that a built executable printed
    in `stdout`, without its quotes."""
    guard case .Some(head) = strip_prefix(stdout.rstrip(), '{"values":[') else:
        raise Error("a JSON line of values")
    guard case .Some(inner) = strip_suffix(head, "]}") else:
        raise Error("a JSON line of values")
    var vals = List[String]()
    for v in inner.split(","):
        vals.append(String(v.strip('"')))
    return vals^


def parse_signed(s: StringSpan, bits: Int) -> Optional[Int128]:
    """`s` read as a signed integer of `bits` bits, at most 128, as Rust's
    `parse` reads it: an optional sign, then decimal digits only."""
    var digits = s
    var negative = False
    if s.startswith("-") or s.startswith("+"):
        negative = s.startswith("-")
        digits = s[byte = 1 : s.byte_length()]
    if digits.byte_length() == 0:
        return None
    var limit = UInt128(1) << UInt128(bits - 1)
    var mag = UInt128(0)
    for b in digits.as_bytes():
        var c = Int(b)
        if c < ord("0") or c > ord("9"):
            return None
        var d = UInt128(c - ord("0"))
        if mag > (limit - d) // 10:
            return None
        mag = mag * 10 + d
    if negative:
        return Int128(0) - Int128(mag)
    if mag == limit:
        return None
    return Int128(mag)


def float_bits(stdout: String, mask: UInt64) raises -> List[UInt64]:
    """The bits of each float value that a built executable printed in
    `stdout`, one JSON line of values, each a float's bits read as a signed
    integer, masked to `mask`."""
    var got = List[UInt64]()
    for v in json_values(stdout):
        guard case .Some(x) = parse_signed(v, 64) else:
            raise Error("a float's bits: ", v)
        got.append(UInt64(Int64(x)) & mask)
    return got^


@fieldwise_init
struct Bits(Copyable, Movable):
    """A small generator of random bits, so that every run checks the same
    values."""

    var state: UInt64
    """The last value drawn, or the seed."""

    def next(mut self) -> UInt64:
        """The next 64 random bits."""
        self.state = (
            self.state * 6_364_136_223_846_793_005 + 1_442_695_040_888_963_407
        )
        return self.state

    def wide(mut self) -> UInt128:
        """The next 128 random bits: two draws, the first one high."""
        var high = UInt128(self.next())
        return (high << 64) | UInt128(self.next())


def values(vals: List[String]) -> String:
    """The JSON line a built executable prints for `vals`."""
    var quoted = List[String]()
    for v in vals:
        quoted.append(String('"', v, '"'))
    return String('{"values":[', String(",").join(quoted), "]}\n")


def shown(exe: String, args: List[String]) -> String:
    """`exe` and `args`, for the message of a failed check."""
    return String(exe, " [", String(", ").join(args), "]")


def expect(exe: String, args: List[String], expected: List[String]) raises:
    """Runs `exe` with `args` and checks that it prints `expected`."""
    var ran = run(exe, args)
    var why = shown(exe, args)
    assert_equal(ran.status, 0, why)
    assert_equal(ran.stdout, values(expected), why)
    assert_equal(ran.stderr, "", why)


def boundaries(w: UInt32) -> List[Int128]:
    """The boundary values of `iW`, read as signed integers: 0, 1, -1, the
    minimum and the maximum, or at `i1` `false` (0) and `true` (-1)."""
    if w == 1:
        return [0, -1]
    var min = Int128(0) - (Int128(1) << Int128(w - 1))
    return [0, 1, -1, min, -min - 1]


def spell(w: UInt32, v: Int128) -> String:
    """The spelling of a value of `iW` in koan and on the command line."""
    if w == 1:
        return "true" if (v & 1) == 1 else "false"
    return String(v)


def wrap(w: UInt32, x: Int128) -> Int128:
    """`x` wrapped to `w` bits, read as signed. `w` is at most 64."""
    var m = Int128(1) << Int128(w)
    var s = x % m
    if s >= m // 2:
        return s - m
    return s


def one_value(stdout: String) -> Optional[String]:
    """The one value of the JSON line `stdout`, without its quotes."""
    guard case .Some(head) = strip_prefix(stdout, '{"values":["') else:
        return None
    return strip_suffix(head, '"]}\n')


def expect_any(exe: String, args: List[String], w: UInt32) raises:
    """Runs `exe` with `args` and checks that it prints one value of `iW`,
    whichever it is: the result where the source's is poison."""
    var ran = run(exe, args)
    var of_type = False
    if case .Some(v) = one_value(ran.stdout):
        if w == 1:
            of_type = v == "true" or v == "false"
        elif case .Some(x) = parse_signed(v, 128):
            of_type = wrap(w, x) == x
    assert_true(
        ran.status == 0 and ran.stderr == "" and of_type,
        String(shown(exe, args), ": ", ran.stdout, ran.stderr),
    )


def expect_some_i128(exe: String, args: List[String]) raises:
    """Runs `exe` with `args` and checks that it prints one value of
    `i128`, whichever it is: the result where the source's is poison."""
    var ran = run(exe, args)
    var parses = False
    if case .Some(v) = one_value(ran.stdout):
        if case .Some(_) = parse_signed(v, 128):
            parses = True
    assert_true(
        ran.status == 0 and ran.stderr == "" and parses,
        String(shown(exe, args), ": ", ran.stdout, ran.stderr),
    )


def check_i128(
    exe: String, args: List[String], result: Optional[Int128]
) raises:
    """Checks one run of a function that returns an `i128`: the exact
    result, or any value where it is poison."""
    if case .Some(r) = result:
        expect(exe, args, [String(r)])
    else:
        expect_some_i128(exe, args)


def text(bytes: Span[Byte, _]) raises -> String:
    """`bytes` as text; raises if they are not UTF-8."""
    return String(from_utf8=bytes)


def write_executable(path: String, contents: Span[Byte, _]) raises:
    """Writes `contents` to a new executable file at `path`.

    A child process writes the file, as funk's tests have it, so that no
    process that runs the file can hold it open for writing ("Text file
    busy", ETXTBSY): this process writes `contents` to a file of its own,
    which `sh` copies to `path`."""
    var d = String(tmp_root(), "/exe")
    shell(String("mkdir -p ", quote(d)))
    var staged = String(d, "/contents")
    with open(staged, "w") as f:
        f.write_bytes(contents)
    var ran = run_sh('cat <"$1" >"$2" && chmod 755 "$2"', [staged, path])
    assert_equal(ran.status, 0, ran.stderr)


def F32() -> List[UInt32]:
    """The hard bit patterns of `f32`, which the native float tests share."""
    return [
        0x0000_0000,  # +0
        0x8000_0000,  # -0
        0x0000_0001,  # the smallest subnormal
        0x8000_0001,
        0x007F_FFFF,  # the largest subnormal
        0x3F80_0000,  # 1.0
        0xBF80_0000,  # -1.0
        0x7F7F_FFFF,  # the largest finite value
        0x7F80_0000,  # +inf
        0xFF80_0000,  # -inf
        0x7FC0_0000,  # the quiet NaN
        0xFFC0_0001,  # a quiet NaN with its sign set and a payload
        0x7F80_0001,  # a signalling NaN
        0xFFFF_FFFF,
    ]


def F64() -> List[UInt64]:
    """The hard bit patterns of `f64`."""
    return [
        0,
        0x8000_0000_0000_0000,
        1,
        0x000F_FFFF_FFFF_FFFF,
        0x3FF0_0000_0000_0000,
        0xBFF0_0000_0000_0000,
        0x7FEF_FFFF_FFFF_FFFF,
        0x7FF0_0000_0000_0000,
        0xFFF0_0000_0000_0000,
        0x7FF8_0000_0000_0000,
        0xFFF0_0000_0000_0001,
        0x7FF4_0000_0000_0000,
    ]
