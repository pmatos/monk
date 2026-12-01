"""`monk fmt` and `monk verify` on files, as text and as JSON: the port of
funk's `crates/funk/tests/cli.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.text.chars import is_escaped

from monk_run import (
    DEAD,
    SEVEN,
    dir,
    file,
    monk,
    monk_in,
    read_text,
    replace_first,
    run_sh,
    write_file,
)

comptime BAD_TYPES = (
    "func @f(%a: i32, %b: i64) -> i32 {\n^entry:\n  %c: i32 = add %a, %b @0\n "
    " ret %c @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
)


def lines(text: String) -> List[String]:
    """The lines of `text`, without their line feeds, as Rust's `lines` gives
    them."""
    var out = List[String]()
    for l in text.splitlines():
        out.append(String(l))
    return out^


def any_escaped(text: StringSpan) -> Bool:
    """Whether `text` holds a character that a koan string escapes."""
    for cp in text.codepoints():
        if is_escaped(cp.to_u32()):
            return True
    return False


def test_fmt_prints_the_canonical_form() raises:
    var messy = String(
        String(SEVEN).replace("  ret %c @0", "\tret   %c @0 // done").rstrip()
    )
    var path = file("messy.koan", messy)
    var out = monk(["fmt", path])
    assert_equal(out.status, 0, out.stderr)
    assert_equal(out.stdout, SEVEN)
    out = monk(["fmt", "-"], messy)
    assert_equal(out.stdout, SEVEN)


def test_fmt_check_and_write_act_on_files_that_are_not_canonical() raises:
    var messy = file(
        "check.koan",
        String(SEVEN).replace(
            "locs {\n  @0 = unknown\n}", "locs { @0 = unknown }"
        ),
    )
    var clean = file("clean.koan", SEVEN)
    var out = monk(["fmt", "--check", messy, clean])
    assert_equal(out.status, 1)
    assert_equal(out.stdout, String(messy, "\n"))
    out = monk(["fmt", "--write", messy, clean])
    assert_equal(out.status, 0, out.stderr)
    assert_equal(read_text(messy), SEVEN)
    assert_equal(monk(["fmt", "--check", messy]).status, 0)


def test_fmt_does_not_validate() raises:
    var path = file("fmt-dead.koan", DEAD)
    var out = monk(["fmt", path])
    assert_equal(out.status, 0)
    assert_equal(out.stdout, DEAD)


def test_verify_is_silent_on_a_valid_module() raises:
    var out = monk(["verify", file("seven.koan", SEVEN)])
    assert_equal(out.status, 0)
    assert_equal(out.stdout.byte_length(), 0)
    assert_equal(out.stderr.byte_length(), 0)


def test_a_parse_error_carries_its_text_position() raises:
    var path = file("bad-types.koan", BAD_TYPES)
    for cmd in ["fmt", "verify"]:
        var out = monk([String(cmd), path])
        assert_equal(out.status, 1)
        var err = out.stderr
        assert_true(
            err.startswith(
                String(path, ":3:13: parse error: op add does not decode")
            ),
            err,
        )
        out = monk([String(cmd), "--json", path])
        var json = out.stdout
        assert_true('"verdict":"parse-error"' in json, json)
        assert_true(
            '"kind":"parse-error"' in json and '"line":3,"column":13' in json,
            json,
        )


def test_a_validation_error_carries_its_ir_location() raises:
    var path = file("dead.koan", DEAD)
    var out = monk(["verify", path])
    assert_equal(out.status, 1)
    assert_equal(
        out.stderr,
        String(
            path,
            (
                ": validation error in @f ^dead: block ^dead is not reachable"
                ' from the entry (at @1 = "f.c":3:1 to 3:9)\n'
            ),
        ),
    )
    out = monk(["verify", "--json", path])
    var json = out.stdout
    var expected = (
        '"verdict":"validation-error","diagnostics":[{"kind":"validation-error","message":"block'
        " ^dead is not reachable from the"
        ' entry","func":"f","block":"dead","op":null,"loc":{"ref":1,"location":"\\"f.c\\":3:1'
        ' to 3:9"}}]}'
    )
    assert_true(json.endswith(String(expected, "\n")), json)


def test_json_reports_one_line_per_file() raises:
    var ok = file("json-ok.koan", SEVEN)
    var out = monk(
        ["verify", "--json", ok, file("json-dead.koan", DEAD), "-"],
        "locs {\n}\n",
    )
    var ls = lines(out.stdout)
    assert_equal(len(ls), 3)
    assert_equal(
        ls[0],
        String('{"file":"', ok, '","verdict":"accepted","diagnostics":[]}'),
    )
    assert_true("validation-error" in ls[1])
    assert_equal(ls[2], '{"file":"-","verdict":"accepted","diagnostics":[]}')
    out = monk(["fmt", "--json", "-"], "locs { }")
    assert_equal(
        out.stdout,
        (
            '{"file":"-","verdict":"accepted","diagnostics":[],"canonical":false,"text":"locs'
            ' {\\n}\\n"}\n'
        ),
    )


def test_usage_and_io_errors_exit_with_2() raises:
    var usage: List[List[String]] = [
        [],
        ["build"],
        ["fmt"],
        ["verify", "--check", "x"],
        ["fmt", "--write", "-"],
        ["fmt", "--check", "--write", "x"],
    ]
    for args in usage:
        var out = monk(args)
        assert_equal(out.status, 2, String(args))
        assert_true("usage: monk" in out.stderr, String(args))
    var out = monk(["verify", "--json", "/nonexistent/x.koan"])
    assert_equal(out.status, 2)
    assert_true('"verdict":"io-error"' in out.stdout)
    assert_equal(monk(["verify", "-", "-"]).status, 2)
    var helps: List[List[String]] = [
        ["--help"],
        ["help"],
        ["fmt", "--help"],
        ["verify", "x.koan", "-h"],
    ]
    for help in helps:
        out = monk(help)
        assert_equal(out.status, 0, String(help))
        assert_true(out.stdout.startswith("usage: monk"), String(help))
    assert_true(monk(["--version"]).stdout.startswith("monk "))


def test_an_argument_that_is_not_utf8_is_a_usage_error() raises:
    var out = run_sh(
        'exec "$0" verify "$(printf ' + "'bad\\377.koan'" + ')"', []
    )
    assert_equal(out.status, 2)
    assert_true("is not UTF-8" in out.stderr)


def test_text_mode_prints_each_validation_error_on_its_own_line() raises:
    var path = file(
        "two-errors.koan",
        String(DEAD)
        .replace("const 1 @1", "const 1 @9")
        .replace("ret %d @1", "ret %d @9"),
    )
    var out = monk(["verify", path])
    assert_equal(out.status, 1)
    var err = out.stderr
    var ls = lines(err)
    assert_equal(len(ls), 3, err)
    var prefix = String(path, ": validation error in @f ^dead")
    for l in ls:
        assert_true(l.startswith(prefix), err)
    assert_true(
        ls[1].endswith(
            "op 0: location reference @9 is not in the location table (at @9)"
        )
    )


def test_quoted_symbols_are_spelled_canonically_in_every_report() raises:
    var hidden = 'func @"\\u{85}\\u{202e}"() {\n^e:\n  ret @0\n}\n'
    var path = file(
        "hidden.koan",
        String(hidden, "\n", hidden, "\nlocs {\n  @0 = unknown\n}\n"),
    )
    var out = monk(["verify", path])
    assert_equal(
        out.stderr,
        String(
            path,
            (
                ': validation error in @"\\u{85}\\u{202e}": the symbol'
                ' @"\\u{85}\\u{202e}" names more than one item\n'
            ),
        ),
    )
    out = monk(["verify", "--json", path])
    var json = out.stdout
    assert_true('"func":"\\u0085\\u202e"' in json, json)
    assert_false(any_escaped(json.rstrip()), json)
    path = file(
        "inject.koan",
        (
            'func @"a\\nb\\u{1b}[31mRED\\u{202e}x"() {\n^e:\n  ret %x'
            " @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        ),
    )
    out = monk(["verify", path])
    var err = out.stderr
    assert_equal(len(lines(err)), 1, err)
    assert_true(err.endswith('in @"a\\nb\\u{1b}[31mRED\\u{202e}x"\n'), err)
    assert_false(any_escaped(err.rstrip()), err)


def test_the_exit_status_is_the_largest_over_the_files() raises:
    var seven = file("status-seven.koan", SEVEN)
    var bad = file("status-bad.koan", BAD_TYPES)
    var missing = String("/nonexistent/status.koan")
    var runs: List[List[String]] = [
        [seven, bad],
        [bad, seven],
        [missing, bad],
        [bad, missing, seven],
    ]
    var statuses: List[Int] = [1, 1, 2, 2]
    for i in range(len(runs)):
        for cmd in ["fmt", "verify"]:
            var args: List[String] = [String(cmd)]
            args.extend(runs[i].copy())
            assert_equal(monk(args).status, statuses[i], String(args))


def test_fmt_check_json_reports_canonical_and_sets_the_exit_status() raises:
    var messy = file("check-json.koan", String(SEVEN).replace("  ret", "\tret"))
    var clean = file("check-json-clean.koan", SEVEN)
    var out = monk(["fmt", "--check", "--json", messy, clean])
    assert_equal(out.status, 1)
    var ls = lines(out.stdout)
    assert_equal(len(ls), 2)
    assert_equal(
        ls[0],
        String(
            '{"file":"',
            messy,
            '","verdict":"accepted","diagnostics":[],"canonical":false}',
        ),
    )
    assert_equal(
        ls[1],
        String(
            '{"file":"',
            clean,
            '","verdict":"accepted","diagnostics":[],"canonical":true}',
        ),
    )
    out = monk(["fmt", "--check", "--json", clean])
    assert_equal(out.status, 0)


def test_files_after_double_dash_are_files_even_when_they_look_like_options() raises:
    var cwd = dir("dash")
    write_file(String(cwd, "/--odd.koan"), SEVEN)
    write_file(String(cwd, "/-h"), SEVEN)
    var out = monk_in(cwd, ["verify", "--json", "--", "--odd.koan", "-h"])
    assert_equal(out.status, 0, out.stderr)
    var json = out.stdout
    assert_true(
        json.startswith('{"file":"--odd.koan","verdict":"accepted"'), json
    )
    assert_true('{"file":"-h","verdict":"accepted"' in json, json)
    out = monk_in(cwd, ["verify", "--odd.koan"])
    assert_equal(out.status, 2)
    assert_true(out.stderr.startswith("monk: unknown option --odd.koan"))


def test_output_that_cannot_be_written_is_an_io_error() raises:
    var seven = file("full.koan", SEVEN)
    var runs: List[List[String]] = [["--help"], ["--version"], ["fmt", seven]]
    for args in runs:
        var out = run_sh('exec "$0" "$@" >/dev/full', args)
        assert_equal(out.status, 2, String(args))
        var err = out.stderr
        assert_true(err.startswith("monk: cannot write standard output: "), err)
        assert_false("panicked" in err, err)


def test_standard_output_and_error_interleave_in_order_on_one_file() raises:
    """Standard output is buffered by line and standard error is not
    (`docs/decisions/rust-ir-and-tools-monk.md#standard-streams`), so on one
    file each file's output and diagnostics come in the order monk reaches
    them."""
    var ok = file("interleave-ok.koan", DEAD)
    var bad = file("interleave-bad.koan", "func @f(\n")
    var nc = file("interleave-nc.koan", replace_first(SEVEN, "  %c", "    %c"))
    var parse_error = monk(["fmt", bad]).stderr
    assert_true(": parse error: " in parse_error, parse_error)
    var out = run_sh('exec "$0" "$@" 2>&1', ["fmt", ok, bad, nc])
    assert_equal(out.status, 1)
    assert_equal(out.stdout, String(DEAD, parse_error, SEVEN))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
