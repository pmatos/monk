"""How a built executable is invoked: the function by its koan name, its
arguments spelled as koan constants, and a bad command line reported in
one line on standard error with exit status 2
(`docs/decisions/x86-64-backend-executable.md#running-one-function`): the
port of funk's `crates/funk/tests/invoke.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_common import build, expect, func, module, run
from monk_run import dir, run_sh, shell, quote


def program(name: String) raises -> String:
    return build(
        name,
        module(
            [
                func("i1", "%x: i1", "i1", ["ret %x"]),
                func("i8", "%x: i8", "i8", ["ret %x"]),
                func("i64", "%x: i64", "i64", ["ret %x"]),
                func("two", "%a: i8, %b: i8", "i8", ["ret %b"]),
            ]
        ),
    )


def refused(exe: String, args: List[String], why: String) raises:
    """Runs `exe` with `args` and checks that it fails with status 2,
    prints nothing on standard output, and says `why` on standard error.
    """
    var ran = run(exe, args)
    var err = ran.stderr
    var shown = String("[", String(", ").join(args), "]")
    assert_equal(ran.status, 2, String(shown, ": ", err))
    assert_equal(ran.stdout, "", shown)
    assert_true(why in err, String(shown, ": ", err))
    # It ends with a newline, so its lines are its newlines.
    assert_true(
        err.endswith("\n") and err.count("\n") == 1, String(shown, ": ", err)
    )


def test_a_function_is_named_as_koan_writes_it() raises:
    var exe = program("names")
    expect(exe, ["@two", "1", "2"], ["2"])
    var shown = exe
    var ran = run(exe, List[String]())
    assert_equal(ran.status, 2)
    assert_equal(ran.stderr, String("usage: ", shown, " @FUNCTION ARG...\n"))
    refused(exe, ["two", "1", "2"], "no function two in this program")
    refused(
        exe,
        ['@"two"', "1", "2"],
        'no function @"two" in this program',
    )
    refused(exe, ["@tw"], "no function @tw in this program")
    refused(exe, ["@twos"], "no function @twos in this program")
    refused(exe, ["@two", "1"], "@two takes 2 arguments, not 1")
    refused(
        exe,
        ["@two", "1", "2", "3"],
        "@two takes 2 arguments, not 3",
    )


def test_arguments_take_the_spelling_of_koan_constants() raises:
    var exe = program("spellings")
    expect(exe, ["@i1", "true"], ["true"])
    expect(exe, ["@i1", "false"], ["false"])
    var i8s: List[String] = ["0", "1", "-1", "-128", "127", "99", "-10"]
    for v in i8s:
        expect(exe, ["@i8", v], [v])
    var i64s: List[String] = [
        "9223372036854775807",
        "-9223372036854775808",
        "1000000000000",
    ]
    for v in i64s:
        expect(exe, ["@i64", v], [v])
    var fs: List[String] = ["@i1", "@i8", "@i64"]
    var bad: List[List[String]] = [
        [
            "1",
            "0",
            "-1",
            "True",
            "TRUE",
            "",
            "true ",
            "truex",
            "f",
            "yes",
        ],
        [
            "128",
            "-129",
            "-0",
            "007",
            "00",
            "+1",
            "",
            "-",
            "1x",
            " 1",
            "1 ",
            "0x10",
            "1e2",
            "true",
            "--1",
        ],
        [
            "9223372036854775808",
            "-9223372036854775809",
            "18446744073709551616",
            "-18446744073709551616",
            "99999999999999999999999",
        ],
    ]
    for i in range(len(fs)):
        var f = fs[i]
        var ty = String(f[byte = 1 : f.byte_length()])
        for arg in bad[i]:
            refused(
                exe,
                [f, arg],
                String(arg, " is not a value of type ", ty),
            )


def test_control_characters_from_the_command_line_are_escaped() raises:
    var exe = program("controls")
    refused(exe, ["@i8", "1\n2"], "1\\x0a2 is not a value of type i8")
    refused(
        exe,
        ["@no\r\x7f\tne"],
        "no function @no\\x0d\\x7f\\x09ne in this program",
    )
    refused(
        exe,
        ["@two", "1", "\x1b[31m"],
        "\\x1b[31m is not a value of type i8",
    )
    refused(exe, ["@i8", "é"], "é is not a value of type i8")
    # The program runs as `a\nb`: by that name, through `PATH`, as the
    # shell finds a command.
    var d = dir("invoke-arg0")
    var name = "a\nb"
    shell(String("ln -s ", quote(exe), " ", quote(String(d, "/", name))))
    var ran = run_sh('PATH="$1:$PATH"; export PATH; exec "$2"', [d, name])
    assert_equal(ran.status, 2)
    assert_equal(ran.stderr, "usage: a\\x0ab @FUNCTION ARG...\n")


def test_a_closed_pipe_ends_the_program_with_status_2() raises:
    var exe = program("pipe")
    # Standard output is a FIFO whose one reader has closed it, and SIGPIPE
    # is at its default action, as Rust's `Command` leaves it in a child.
    var d = dir("invoke-pipe")
    var script = (
        'mkfifo "$1/fifo" && { : <"$1/fifo" & exec 3>"$1/fifo"; wait;'
        ' exec env --default-signal=PIPE "$2" @i8 5 >&3 3>&-; }'
    )
    var ran = run_sh(script, [d, exe])
    assert_equal(ran.status, 2, String(ran.stdout, ran.stderr))
    assert_equal(ran.stderr, "")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
