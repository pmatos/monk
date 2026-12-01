"""The test of funk's `lib.rs`."""

from std.pathlib import Path
from std.testing import TestSuite, assert_equal

from monk_x86_64.program import object_path


def test_the_object_file_is_named_after_the_executable() raises:
    assert_equal(object_path(Path("out/add")), Path("out/add.o"))
    assert_equal(object_path(Path("a.out")), Path("a.out.o"))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
