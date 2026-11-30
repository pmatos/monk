# What monk's driver needs from the system: running as and ld with their
# output captured, renaming a file into place, raw bytes on stdin and the
# exit code. Only safe APIs: Process.run through /bin/sh, and external_call
# with C string spans.
from std.ffi import external_call, c_int
from std.os import mkdir
from std.os.path import exists
from std.os.process import Process
from std.testing import assert_equal, assert_true, TestSuite

comptime DIR = "/tmp/monk-probe-system"


def quote(s: String) -> String:
    return "'" + s.replace("'", "'\\''") + "'"


def run_capture(
    prog: String, args: List[String], out_path: String, err_path: String
) raises -> Int:
    var cmd = String("exec ") + quote(prog)
    for ref a in args:
        cmd += " " + quote(a)
    cmd += " >" + quote(out_path) + " 2>" + quote(err_path)
    var p = Process.run("/bin/sh", ["-c", cmd])
    var st = p.wait()
    return st.exit_code.value() if st.exit_code else -1


def setup() raises:
    if not exists(DIR):
        mkdir(DIR)


def test_tool_failure_is_captured() raises:
    setup()
    var d = String(DIR)
    var code = run_capture(
        "as",
        ["--64", "-o", d + "/x.o", d + "/it's missing.s"],
        d + "/out",
        d + "/err",
    )
    assert_equal(code, 1)
    assert_true("can't open" in open(d + "/err", "r").read())


def test_missing_tool_is_127() raises:
    setup()
    var d = String(DIR)
    var code = run_capture("monk-no-such-tool", [], d + "/out", d + "/err")
    assert_equal(code, 127)


def test_rename() raises:
    setup()
    var src = String(DIR) + "/a"
    var dst = String(DIR) + "/b"
    with open(src, "w") as f:
        f.write("x")
    var rc = external_call["rename", c_int](
        src.as_c_string_span(), dst.as_c_string_span()
    )
    assert_equal(rc, 0)
    assert_true(exists(dst))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
