"""The test of funk's `crates/funk/src/json.rs`: strings are escaped."""

from std.testing import TestSuite, assert_equal

from monk.json import Field, Json


def test_strings_are_escaped() raises:
    var v = Json.obj(
        [
            Field(
                "s",
                Json.str('a"b\\c\n\x01\u2028é\x85\u202e\U000e007f'),
            ),
            Field("n", Json.num(3)),
            Field("x", Json.arr([Json.null(), Json.bool_(True)])),
        ]
    )
    assert_equal(
        v.render(),
        '{"s":"a\\"b\\\\c\\n\\u0001\\u2028é\\u0085\\u202e\\udb40\\udc7f","n":3,"x":[null,true]}',
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
