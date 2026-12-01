"""Tests of monk.streams and monk_sys.libc."""

from std.testing import assert_equal, assert_false, assert_true, TestSuite

from monk_sys.libc import EBADF, close, dup, is_cloexec, is_open, open_dev_null
from monk.streams import Output, os_error, read_fd


def test_os_error_reads_as_rust_prints_it() raises:
    assert_equal(os_error(EBADF), "Bad file descriptor (os error 9)")
    assert_equal(os_error(32), "Broken pipe (os error 32)")
    assert_equal(os_error(2), "No such file or directory (os error 2)")


def test_a_closed_descriptor_fails_every_write() raises:
    assert_false(is_open(1000))
    var out = Output(1000, True)
    assert_equal(out.write("line\n"), EBADF)
    assert_equal(out.write("x"), EBADF)
    assert_equal(out.flush(), 0)


def test_dev_null_takes_every_write() raises:
    var fd = open_dev_null()
    assert_true(fd >= 0)
    assert_true(is_open(fd))
    var line = Output(fd, True)
    assert_equal(line.write("no newline"), 0)
    assert_equal(len(line.pending), 10)
    assert_equal(line.write(" then one\nand more"), 0)
    assert_equal(len(line.pending), 8)
    assert_equal(line.flush(), 0)
    assert_equal(len(line.pending), 0)
    var raw = Output(fd, False)
    assert_equal(raw.write("unbuffered"), 0)
    assert_equal(len(raw.pending), 0)
    close(fd)


def test_a_duplicate_is_above_2_and_closed_on_exec() raises:
    var fd = open_dev_null()
    var d = dup(fd)
    assert_true(d >= 3)
    assert_true(d != fd)
    assert_true(is_cloexec(d))
    close(d)
    close(fd)


def test_dev_null_reads_empty() raises:
    var fd = open_dev_null()
    assert_equal(len(read_fd(fd)), 0)
    close(fd)


def test_reading_a_closed_descriptor_raises() raises:
    try:
        _ = read_fd(1000)
    except e:
        assert_equal(String(e), "Bad file descriptor (os error 9)")
        return
    assert_true(False, "read_fd(1000) returned")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
