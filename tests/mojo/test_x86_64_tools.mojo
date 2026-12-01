"""The tests of funk's `tools.rs`."""

from std.os.path import exists
from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_not_equal,
    assert_true,
)

from monk_x86_64.files import write_file
from monk_x86_64.paths import join, parent_or_dot
from monk_x86_64.tools import TempDir, operand, run
from x86_64_run import temp_dir


def test_temporary_directories_are_fresh_and_removed() raises:
    var base = temp_dir()
    var a = TempDir.new_in(base)
    var b = TempDir.new_in(base)
    assert_not_equal(a.path, b.path)
    assert_equal(parent_or_dot(a.path), parent_or_dot(join(base, "x")))
    write_file(a.join("x"), "x")
    var path = a.path.copy()
    _ = a^
    assert_false(exists(path))
    _ = b^
    var missing = join(join(base, "monk-no-such-directory"), "x")
    try:
        _ = TempDir.new_in(missing)
    except err:
        assert_true(
            "cannot create a temporary directory" in String(err), String(err)
        )
        return
    raise Error("a temporary directory in a missing directory was created")


def test_paths_that_start_with_a_dash_are_not_options() raises:
    assert_equal(operand("-x"), "./-x")
    assert_equal(operand("out/-x"), "out/-x")
    assert_equal(operand("/tmp/-x"), "/tmp/-x")


def test_a_missing_tool_is_reported() raises:
    var dir = TempDir.new_in(temp_dir())
    var capture = dir.join("tool")
    try:
        run("the tool", ["monk-no-such-tool"], capture)
    except err:
        assert_true("not installed" in String(err), String(err))
        dir^.close()
        return
    raise Error("a missing tool ran")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
