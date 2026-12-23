"""What lowering aggregates that pass by value adds to a function's stack
need, and what it refuses (#53's stage 6,
`docs/decisions/x86-64-backend-abi.md#aggregates`): an `sret` slot counts
as an `alloca` does, so one made in a loop leaves the need unbounded; a
call whose stack arguments need 32-byte alignment counts the bytes that
aligning may skip; a scripted build passes aggregates to C only when it
tracks pointer provenance, whose services copy a `byval` source, name an
`sret` slot and fill it (#53's stage 8), at a call through a pointer
as at a direct one. A
module the backend must refuse is parsed without validation, so the test
reaches the backend's own check even where monk_ir's verifier would
reject the module first.
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_x86_64.program import compile
from common import parse_ok
from x86_64_byvalue_common import LAYOUTS, valid
from x86_64_common import lowered_needs, shown

comptime MKPAIR = """func @mkpair(%x: i64) -> ptr sret(@pair) {
^e:
  %p: ptr = alloca stack i64 2 @0
  ret %p @0
}

"""
"""A function with an `sret` result in registers."""


def text_of(funcs: String) -> String:
    """The module of the layouts and `funcs`."""
    return String(LAYOUTS, funcs, "\nlocs {\n  @0 = unknown\n}\n")


def rejected(
    funcs: String, provenance: Bool = False, scripted: Bool = False
) raises -> String:
    """The diagnostics of compiling the module of `funcs`, which must not
    compile."""
    var m = parse_ok(text_of(funcs))
    try:
        _ = compile(m, provenance or scripted, False, provenance)
    except ds:
        return shown(ds)
    raise Error(String("compiled a module it must reject:\n", funcs))


def test_an_sret_slot_counts_as_an_alloca() raises:
    var needs = lowered_needs(
        text_of(
            String(
                MKPAIR,
                """func @once(%x: i64) -> ptr {
^e:
  %r: ptr = call @mkpair %x @0
  ret %r @0
}

func @looped(%n: i64) -> ptr {
^e:
  %r: ptr = call @mkpair %n @0
  br ^l(%r) @0
^l(%q: ptr):
  %s: ptr = call @mkpair %n @0
  %a: i64 = ptr_expose %q @0
  %b: i64 = ptr_expose %s @0
  %more: i1 = icmp eq %a, %b @0
  cond_br %more, ^l(%s), ^d @0
^d:
  ret %s @0
}
""",
            )
        )
    )
    assert_false(needs[1].unbounded)
    # The slot's 16 bytes beside the callee's need and the return address.
    assert_true(needs[1].bytes >= needs[0].bytes + 16 + 8)
    assert_true(needs[2].unbounded)


def test_an_over_aligned_stack_argument_counts_its_realignment() raises:
    var needs = lowered_needs(
        text_of(
            """func @w(%s: ptr byval(@wide)) -> i64 {
^e:
  %z: i64 = const 0 @0
  ret %z @0
}

func @plain(%s: ptr) -> i64 {
^e:
  %z: i64 = const 0 @0
  ret %z @0
}

func @calls_w(%p: ptr) -> i64 {
^e:
  %r: i64 = call @w %p @0
  ret %r @0
}

func @calls_plain(%p: ptr) -> i64 {
^e:
  %r: i64 = call @plain %p @0
  ret %r @0
}
"""
        )
    )
    # 64 bytes of arguments and 16 that aligning to 32 may skip, against
    # none, and a slot for `%rsp` in the frame.
    assert_true(needs[2].bytes >= needs[3].bytes + 64 + 16)


def test_a_scripted_call_to_c_passes_an_aggregate_only_with_provenance() raises:
    var said = rejected(
        """extern @ext(%s: ptr byval(@pair)) -> i64 {
}

func @f(%p: ptr) -> i64 {
^e:
  %r: i64 = call @ext %p @0
  ret %r @0
}
""",
        scripted=True,
    )
    assert_true("only when it tracks pointer provenance" in said, said)


def test_a_marker_that_names_no_layout_is_reported() raises:
    var said = rejected(
        """func @f(%s: ptr byval(@missing)) -> i64 {
^e:
  %z: i64 = const 0 @0
  ret %z @0
}
"""
    )
    assert_true("no layout @missing" in said, said)


def test_a_tail_call_must_return_as_its_caller_does() raises:
    var said = rejected(
        String(
            MKPAIR,
            """func @f(%x: i64) -> ptr {
^e:
  tail_call @mkpair %x @0
}
""",
        )
    )
    assert_true("returns its sret result otherwise" in said, said)


def test_a_provenance_build_copies_sources_and_fills_slots() raises:
    var m = valid(
        text_of(
            String(
                MKPAIR,
                """func @take(%s: ptr byval(@pair)) -> i64 {
^e:
  %z: i64 = const 0 @0
  ret %z @0
}

func @remake(%x: i64) -> ptr sret(@pair) {
^e:
  tail_call @mkpair %x @0
}

func @f(%x: i64) -> i64 {
^e:
  %r: ptr = call @remake %x @0
  %y: i64 = call @take %r @0
  ret %y @0
}
""",
            )
        )
    )
    var asm: String
    try:
        asm = compile(m, True, False, True).module.copy()
    except ds:
        raise Error(shown(ds))
    # `@f`'s slot, `@mkpair`'s `ret` into it, `@take`'s copy of its
    # source, and `@remake`'s hop, which keeps the slot.
    assert_equal(asm.count("call\t__monk_prov_slot"), 1, asm)
    assert_equal(asm.count("call\t__monk_prov_give"), 1, asm)
    assert_equal(asm.count("call\t__monk_prov_byval"), 1, asm)
    assert_equal(asm.count("call\t__monk_prov_tail"), 1, asm)


def test_a_scripted_call_through_a_pointer_passes_a_declarations_aggregates() raises:
    # koan-ref's pick copies by the picked declaration's markers, as a
    # direct call does, so the site compares with each stub that passes
    # an aggregate and calls it by the declaration's convention.
    var m = valid(
        text_of(
            """extern @send(%s: ptr byval(@pair)) -> i64 {
}

extern @fill(%x: i64) -> ptr sret(@pair) {
}

func @f(%p: ptr, %x: i64) -> i64 {
^e:
  %s: ptr = funcaddr @send @0
  %r: i64 = call_indirect params(ptr) results(i64) %s, %p @0
  %g: ptr = funcaddr @fill @0
  %b: ptr = call_indirect params(i64) results(ptr) %g, %x @0
  ret %r @0
}
"""
        )
    )
    var asm: String
    try:
        asm = compile(m, True, False, True).module.copy()
    except ds:
        raise Error(shown(ds))
    for stub in ["__monk_world_call_73656e64", "__monk_world_call_66696c6c"]:
        assert_true(
            String("leaq\t", stub, "(%rip), %rax\n\tcmpq\t") in asm, asm
        )
        assert_equal(asm.count(String("call\t", stub, "\n")), 1, asm)
    assert_equal(asm.count("call\t__monk_prov_slot"), 1, asm)


def test_a_build_that_observes_memory_registers_copies_and_slots() raises:
    var m = valid(
        text_of(
            String(
                MKPAIR,
                """func @take(%s: ptr byval(@pair)) -> i64 {
^e:
  %z: i64 = const 0 @0
  ret %z @0
}

func @f(%x: i64) -> i64 {
^e:
  %r: ptr = call @mkpair %x @0
  %y: i64 = call @take %r @0
  ret %y @0
}
""",
            )
        )
    )
    var asm: String
    try:
        asm = compile(m, False, True).module.copy()
    except ds:
        raise Error(shown(ds))
    # `@mkpair`'s `alloca`, `@take`'s copy and `@f`'s slot.
    assert_equal(asm.count("__monk_world_stack@GOTPCREL"), 3, asm)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
