"""Tests of monk_ir.dialects.core.types: the tests of funk's
`dialects/core/types.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.types import (
    CoreType,
    FLOAT,
    MAX_MEMORY,
    MAX_WIDTH,
    PTR,
    check,
    core_type,
    float_aliases,
    float_type,
    int_type,
    memory,
    ptr_type,
)
from monk_ir.ir.attr import Attr, Type
from monk_ir.registry.spec import TypeCheck


def is_invalid(c: Optional[TypeCheck]) -> Bool:
    """Whether `c` says the type decodes but is not valid."""
    if not c:
        return False
    match c.value():
        case .invalid(_):
            return True
        case _:
            return False


def malformed(c: Optional[TypeCheck]) -> Optional[String]:
    """Why `c` says the type does not decode, if it does."""
    if not c:
        return None
    match c.value():
        case .malformed(why):
            return why
        case _:
            return None


def valid(c: Optional[TypeCheck]) -> Bool:
    """Whether `c` says the type is valid."""
    return Bool(c) and c.value() == TypeCheck.valid()


def word(s: String) -> Optional[TypeCheck]:
    """What the core says about the type written `s`."""
    return check(Type.word(s))


def test_core_types_decode_as_the_spec_says() raises:
    assert_true(core_type(int_type(1)) == Optional(CoreType.int(1)))
    assert_true(
        core_type(int_type(MAX_WIDTH)) == Optional(CoreType.int(MAX_WIDTH))
    )
    assert_true(core_type(Type.word("ptr")) == Optional(CoreType.ptr(0)))
    assert_true(not core_type(Type.word("i16777216")))
    assert_true(not core_type(Type.word("i032")))
    assert_true(not core_type(Type.word("u8")))
    assert_true(not core_type(Type.app("i8", [])))
    assert_true(valid(word("i32")))
    assert_true(is_invalid(word("i0")))
    assert_true(valid(word("ptr")))
    assert_true(Bool(malformed(word("i99999999999999999999"))))
    assert_true(Bool(malformed(word("i00"))))
    assert_true(not word("index"))


def float(e: Int128, m: Int128) -> Type:
    """The generic float type of `e` and `m`."""
    return Type.app(FLOAT, [Attr.int(e), Attr.int(m)])


def test_each_float_format_has_one_spelling() raises:
    for a in float_aliases():
        var name = a[0]
        var e = a[1]
        var m = a[2]
        assert_true(float_type(e, m) == Type.word(name))
        assert_true(
            core_type(Type.word(name)) == Optional(CoreType.float(e, m))
        )
        var why = malformed(check(float(Int128(e), Int128(m))))
        assert_true(Bool(why) and name in why.value(), name)
    assert_true(float_type(5, 2) == float(5, 2))
    assert_true(core_type(float(5, 2)) == Optional(CoreType.float(5, 2)))
    assert_true(valid(check(float(4, 3))))
    assert_true(valid(check(float(2, 1))))


def test_float_formats_are_bounded_as_the_spec_says() raises:
    var invalid: List[Tuple[Int128, Int128]] = [
        (Int128(1), Int128(1)),
        (Int128(2), Int128(0)),
        (Int128(0), Int128(0)),
        (Int128(0), Int128(5)),
    ]
    for p in invalid:
        assert_true(
            is_invalid(check(float(p[0], p[1]))), String(p[0], " ", p[1])
        )
    var widest = Int128(MAX_WIDTH) - 3
    assert_true(valid(check(float(2, widest))))
    var bad: List[Tuple[Int128, Int128]] = [
        (Int128(2), widest + 1),
        (Int128(-1), Int128(3)),
        (Int128(3), Int128(-1)),
        (Int128(1) << 40, Int128(1)),
    ]
    for p in bad:
        assert_true(
            Bool(malformed(check(float(p[0], p[1])))), String(p[0], " ", p[1])
        )
    assert_true(not check(Type.app(FLOAT, [Attr.int(5)])))
    assert_true(not check(Type.app("f32", [])))
    assert_true(not check(Type.word("float")))


def ptr(n: Int128) -> Type:
    """The pointer type of memory `n` in its generic form."""
    return Type.app(PTR, [Attr.int(n)])


def test_each_pointer_type_has_one_spelling() raises:
    assert_true(ptr_type(0) == Type.word("ptr"))
    assert_true(ptr_type(1) == ptr(1))
    for n in [UInt32(0), UInt32(1), UInt32(7), MAX_MEMORY]:
        assert_true(core_type(ptr_type(n)) == Optional(CoreType.ptr(n)))
    var why = malformed(check(ptr(0)))
    assert_true(Bool(why) and why.value() == "ptr(0) is written ptr")
    for n in [Int128(-1), Int128(MAX_MEMORY) + 1, Int128(1) << 40]:
        assert_true(Bool(malformed(check(ptr(n)))), String(n))
    assert_true(not check(Type.app(PTR, [])))
    assert_true(not check(Type.app(PTR, [Attr.int(1), Attr.int(2)])))
    assert_true(not check(Type.app(PTR, [Attr.word("x")])))


def test_every_pointer_type_names_its_memory() raises:
    for n in [UInt32(0), UInt32(1), MAX_MEMORY]:
        assert_true(valid(check(ptr_type(n))), String(n))
        assert_true(memory(ptr_type(n)) == Optional(n))
    assert_true(not memory(int_type(8)))
    assert_true(not memory(ptr(0)))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
