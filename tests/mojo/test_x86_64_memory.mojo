"""The tests of funk's lower/memory.rs."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.ir.layout import BIG, LITTLE, MemLayout
from monk_x86_64.lower.realise import realised
from x86_64_common import shown
from x86_64_memory_common import body, matches, unlowered


def test_memory_0_by_default_and_any_byte_memory_are_realised() raises:
    assert_true(realised(List[MemLayout](), 0) == MemLayout.default())
    var one = MemLayout(1, 8, 64, LITTLE, None, False)
    assert_true(realised([one.copy()], 1) == one)
    var missing = False
    try:
        _ = realised(List[MemLayout](), 1)
    except:
        missing = True
    assert_true(missing)
    var cases: List[Tuple[UInt32, UInt32, Int]] = [
        (UInt32(16), UInt32(64), LITTLE),
        (UInt32(8), UInt32(32), LITTLE),
        (UInt32(8), UInt32(64), BIG),
    ]
    for c in cases:
        var e = MemLayout(0, c[0], c[1], c[2], None, False)
        var why = String()
        try:
            _ = realised([e^], 0)
        except err:
            why = String(err)
        assert_true(why.startswith("the x86-64 backend realises a memory"), why)


def test_an_i1_is_stored_as_0_or_1_and_loaded_as_its_byte() raises:
    var asm = body(
        String(
            (
                "func @f(%v: i1) -> i8 {\n^entry:\n  %p: ptr = alloca stack i8"
                " @0\n  "
            ),
            (
                "store nonatomic %v, %p @0\n  %w: i8 = load nonatomic %p @0\n "
                " ret %w @0\n}"
            ),
        )
    )
    assert_true("\tandl\t$1, %eax\n\tmovb\t%al, (%rcx)\n" in asm, asm)
    assert_true("\tmovzbl\t(%rcx), %eax\n" in asm, asm)


def test_an_i128_moves_as_two_eightbytes_and_a_pointer_as_one() raises:
    var asm = body(
        String(
            "func @f(%v: i128, %q: ptr) -> i128, ptr {\n^entry:\n  ",
            "%p: ptr = alloca stack i128 @0\n  store nonatomic %v, %p @0\n  ",
            (
                "%w: i128 = load nonatomic %p @0\n  %r: ptr = alloca stack ptr"
                " @0\n  "
            ),
            (
                "store nonatomic %q, %r @0\n  %s: ptr = load nonatomic align(1)"
                " %r @0\n  "
            ),
            "ret %w, %s @0\n}",
        )
    )
    for line in [
        "\tmovq\t%rax, (%rcx)\n\tmovq\t%rdx, 8(%rcx)\n",
        "\tmovq\t(%rcx), %rax\n\tmovq\t8(%rcx), %rdx\n",
        "\tmovq\t%rax, (%rcx)\n",
        "\tmovq\t(%rcx), %rax\n",
    ]:
        assert_true(line in asm, String(line, "\n", asm))


def test_volatile_accesses_emit_each_ordinary_move_once() raises:
    var source = String(
        "func @f(%v: i128, %b: i8, %p: ptr) -> i128, i8 {\n^entry:\n",
        "  store nonatomic volatile %v, %p @0\n",
        "  %w: i128 = load nonatomic volatile %p @0\n",
        "  store nonatomic volatile %b, %p @0\n",
        "  %x: i8 = load nonatomic volatile %p @0\n  ret %w, %x @0\n}",
    )
    var asm = body(source)
    # The source comments retain the attribute; the machine instructions match.
    assert_equal(
        asm.replace("nonatomic volatile", "nonatomic"),
        body(source.replace("nonatomic volatile", "nonatomic")),
    )
    for line in [
        "\tmovq\t%rax, (%rcx)\n",
        "\tmovq\t%rdx, 8(%rcx)\n",
        "\tmovq\t(%rcx), %rax\n",
        "\tmovq\t8(%rcx), %rdx\n",
        "\tmovb\t%al, (%rcx)\n",
        "\tmovzbl\t(%rcx), %eax\n",
    ]:
        assert_equal(matches(asm, line), 1, line)


def test_an_f32_or_f64_moves_through_xmm0_with_sse_moves() raises:
    var asm = body(
        String(
            "func @f(%a: f32, %b: f64) -> f32, f64 {\n^entry:\n  ",
            "%p: ptr = alloca stack f32 @0\n  store nonatomic %a, %p @0\n  ",
            (
                "%x: f32 = load nonatomic %p @0\n  %q: ptr = alloca stack f64"
                " @0\n  "
            ),
            (
                "store nonatomic align(4) %b, %q @0\n  %y: f64 = load nonatomic"
                " align(4) %q @0\n  "
            ),
            "ret %x, %y @0\n}",
        )
    )
    # An f32 writes its 4 bytes alone: no 8-byte move reaches memory.
    for mov in ["movss", "movsd"]:
        var stored = String("\t", mov, "\t%xmm0, (%rcx)\n")
        var loaded = String("\t", mov, "\t(%rcx), %xmm0\n\tmovq\t%xmm0, ")
        assert_equal(matches(asm, stored), 1, String(stored, "\n", asm))
        assert_equal(matches(asm, loaded), 1, String(loaded, "\n", asm))
    for wide in ["movq\t%rax", "movq\t%xmm0"]:
        assert_true(String("\t", wide, ", (%rcx)\n") not in asm, asm)


def test_a_float_of_another_format_is_reported_where_it_is_defined() raises:
    var cases: List[Tuple[String, Optional[Int]]] = [
        (
            String(
                (
                    "func @f(%p: ptr) -> i16 {\n^entry:\n  %v: f16 = load"
                    " nonatomic %p @0\n  "
                ),
                "%b: i16 = bitcast %v @0\n  ret %b @0\n}",
            ),
            Optional[Int](0),
        ),
        (
            String(
                (
                    "func @f(%v: f128, %p: ptr) {\n^entry:\n  store nonatomic"
                    " %v, %p @0\n  "
                ),
                "ret @0\n}",
            ),
            Optional[Int](None),
        ),
    ]
    for c in cases:
        var text = String(c[0], "\n\nlocs {\n  @0 = unknown\n}\n")
        var ds = unlowered(text)
        assert_equal(len(ds), 1, shown(ds))
        assert_true("lowers i1" in ds[0].message, shown(ds))
        assert_true(ds[0].op == c[1], shown(ds))


def test_ptradd_adds_its_offset_read_as_signed() raises:
    var asm = body(
        String(
            "func @f(%p: ptr, %k: i1, %l: i128) -> ptr {\n^entry:\n  ",
            (
                "%q: ptr = ptradd %p, %k @0\n  %r: ptr = ptradd %q, %l @0\n "
                " ret %r @0\n}"
            ),
        )
    )
    assert_true(
        "\tshlq\t$63, %rcx\n\tsarq\t$63, %rcx\n\taddq\t%rcx, %rax\n" in asm, asm
    )
    assert_equal(matches(asm, "\taddq\t%rcx, %rax\n"), 2, asm)


def test_a_pointer_of_a_memory_the_backend_does_not_realise_is_reported() raises:
    var text = String(
        "layout memory(0, unit(16), pointer(64), little)\n\n",
        (
            "func @f(%p: ptr) -> i16 {\n^entry:\n  %v: i16 = load nonatomic %p"
            " @0\n  "
        ),
        "ret %v @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )
    var ds = unlowered(text)
    assert_equal(len(ds), 1, shown(ds))
    assert_true("memory 0 of 16-bit units" in ds[0].message, shown(ds))


def test_a_result_type_of_such_a_memory_is_reported_with_no_value_of_it() raises:
    var text = String(
        "layout memory(1, unit(16), pointer(64), little)\n\n",
        "func @f() -> ptr(1) {\n^entry:\n  unreachable @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )
    var ds = unlowered(text)
    assert_equal(len(ds), 1, shown(ds))
    assert_true(ds[0].message.startswith("result 1: the x86-64"), shown(ds))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
