"""External declarations (ADR-2026-11-09-1547), on the texts of
`lean/KoanTest/Extern.lean`, so the two parsers reject each malformed
declaration at the same place and the two validators give the same
problems for each declaration: the text reads back and prints as itself, a
header that does not decode is a parse error where it stops, and validation
checks the markers, types and memories of the declaration. A call to a
declaration stays rejected until the run can make one (#51), by both
validators in their own words. The port of funk's
`crates/funk-ir/tests/extern_decl.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Def
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.module import Item
from common import one_func, parse_ok
from koan_checks import assert_messages, messages, rejected_at, round_trips


def ext(params: String, results: String) -> String:
    """The module of `extern @g(params)results`."""
    return one_func(String("extern @g(", params, ")", results, " {\n}\n"))


def test_declarations_read_back_as_written() raises:
    round_trips(ext("%fmt: ptr, ...", " -> i32"))
    round_trips(ext("...", ""))
    var marked = one_func(
        'extern nocallback @"a b"(%x: i8 sext, ...) -> i8 zext {\n}\n'
    )
    round_trips(marked)
    var declaration = parse_ok(marked)
    match declaration.items[0]:
        case .extern_(e):
            assert_true(e.nocallback)
        case _:
            raise Error("expected an external declaration")
    round_trips(ext("", ""))
    round_trips(ext("%c: i8 sext, %n: i32", " -> i8 zext"))
    round_trips(ext("%a: i16 zext, %b: f64, ...", " -> i32, i1 zext"))
    round_trips(one_func('extern @"a b"(%x: i64) -> ptr {\n}\n'))
    round_trips(
        one_func(
            "module @dev() {\n  extern @g(%x: i8 sext) -> i8 {\n  }\n\n}\n"
        )
    )
    round_trips(
        one_func(
            "extern @puts(%s: ptr) -> i32 {\n}\n\nfunc @f() {\n^e:\n  ret"
            " @0\n}\n"
        )
    )
    var m = parse_ok(ext("%fmt: ptr, %c: i8 sext, ...", " -> i32"))
    var want = Extern("g")
    want.params = [Def("fmt", Type.word("ptr")), Def("c", Type.word("i8"))]
    want.results = [Type.word("i32")]
    want.param_attrs = [List[Attr](), [Attr.word("sext")]]
    want.variadic = True
    assert_equal(len(m.items), 1)
    assert_true(m.items[0] == Item.extern_(want^))


def test_existing_ir_constructors_keep_callbacks_enabled() raises:
    var decl = Extern("g", [], [], [], [], True)
    assert_true(decl.variadic)
    assert_true(not decl.nocallback)
    var marked = Extern("g", [], [], [], [], True, True)
    assert_true(marked.nocallback)
    assert_true(decl != marked)


def test_malformed_headers_are_rejected_where_they_stop() raises:
    rejected_at(
        ext("", " zext"), 13, "an extern with no results has no attributes"
    )
    rejected_at(
        one_func("extern @g() {\n^e:\n  ret @0\n}\n"),
        1,
        "an extern has an empty body",
    )
    rejected_at(
        one_func("extern @g() {\n  global @h() size(1) align(1) {\n  }\n\n}\n"),
        1,
        "an extern has an empty body",
    )
    rejected_at(ext("%a: i32, %a: i32", ""), 20, "value %a is defined twice")
    rejected_at(ext("%a: i16777216", ""), 15, "type i16777216 does not decode")
    rejected_at(one_func("externs @g() {\n}\n"), 1, "unknown item kind externs")
    rejected_at(
        one_func("toy.cell @c(%a: i8 sext) {\n}\n"),
        20,
        "only a func's or an extern's parameters carry attributes",
    )


def test_validation_checks_markers_types_and_memories() raises:
    assert_messages(messages(ext("%fmt: ptr, ...", " -> i32")), [])
    assert_messages(messages(ext("%c: i8 sext, %n: i32", " -> i16 zext")), [])
    assert_messages(messages(ext("%b: i1 zext", " -> i1 sext")), [])
    var param: List[String] = [
        "the attributes of parameter %a are not ones its type allows"
    ]
    assert_messages(messages(ext("%a: i32 sext", "")), param)
    assert_messages(messages(ext("%a: ptr zext", "")), param)
    assert_messages(messages(ext("%a: i8 sext zext", "")), param)
    assert_messages(messages(ext("%a: i8 signext", "")), param)
    assert_messages(
        messages(ext("", " -> f32 sext")),
        [
            "the attributes of a result of the declaration are not ones its"
            " type allows"
        ],
    )
    assert_messages(
        messages(ext("%a: i0", "")), ["a type of the declaration is not valid"]
    )
    assert_messages(
        messages(ext("%p: ptr(1)", "")),
        ["a type names memory 1, which the data layout does not declare"],
    )
    var declared = String(
        "layout memory(1, unit(8), pointer(64), little)\n\n",
        ext("%p: ptr(1)", ""),
    )
    assert_messages(messages(declared), [])
    assert_messages(
        messages(
            one_func("extern @f() {\n}\n\nfunc @f() {\n^e:\n  ret @0\n}\n")
        ),
        ["the symbol @f names more than one item"],
    )


def test_a_call_to_a_declaration_is_rejected() raises:
    """A call to a declaration does not validate yet: the run cannot make one
    until the external call rule (#51). Both validators reject it, but they
    word a call's problems differently, so only the verdict is shared."""
    var text = one_func(
        "extern @g(%a: i32) -> i32 {\n}\n\nfunc @f(%a: i32) -> i32 {\n^e:\n "
        " %r: i32 = call @g %a @0\n  ret %r @0\n}\n"
    )
    assert_messages(
        messages(text),
        [
            "op call refers to @g, which names no function",
            (
                "call @g passes (i32) and defines (i32), but no function is"
                " named @g"
            ),
        ],
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
