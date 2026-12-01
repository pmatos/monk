"""Tests of monk_ir.registry.errors.rust_debug: it writes a string as
Rust's `{:?}` does (#27)."""

from std.testing import assert_equal, TestSuite

from monk_ir.registry.errors import rust_debug


def test_rust_debug_escapes_as_rust_does() raises:
    assert_equal(
        rust_debug("a\u00a0b\u0301c\u0378"), '"a\\u{a0}b\\u{301}c\\u{378}"'
    )
    assert_equal(rust_debug('q"\\\n\r\t\0'), '"q\\"\\\\\\n\\r\\t\\0"')
    assert_equal(rust_debug("it's \u00e9 \u4e2d"), '"it\'s \u00e9 \u4e2d"')
    assert_equal(
        rust_debug("\u200b\ue000\u2028"), '"\\u{200b}\\u{e000}\\u{2028}"'
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
