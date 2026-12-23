"""Tests of how the coverage matrix reads a module's text."""

import unittest

import koantext
from koantext import Op, TextError, read, tokens

LOOP = """func @sum(%n: i32) -> i32 {
^entry:
  %zero: i32 = const 0 @1
  br ^loop(%zero, %zero) @1
^body:
  %acc1: i32 = add nsw %acc, %i @3
  %one: i32 = const 1 @3
  %i1: i32 = add nsw %i, %one @3
  br ^loop(%i1, %acc1) @3
^loop(%i: i32, %acc: i32):
  %done: i1 = icmp sge %i, %n @2
  cond_br %done, ^exit(%acc), ^body @2
^exit(%r: i32):
  ret %r @4
}

func @"two words"(%a: i8) -> i8, i64 {
^entry:
  %w: i64 = sext %a @0
  %t: i32 = trunc %w @0
  %s: i32 = call @sum %t @0
  %u: i8, %v: i64 = call @"two words" %a @0
  ret %a, %w @0
}

locs {
  @0 = unknown
  @1 = "sum.c":2:3 to 2:14
  @2 = name("x")
  @3 = fused(@1, @2)
  @4 = callsite(@1 at @2)
}
"""


class Tests(unittest.TestCase):
    def test_tokens(self):
        kinds = [
            (t.kind, t.text)
            for t in tokens('%a.1: i8 = const -5 @12 // note\n call @"x y" @f ^b ->')
        ]
        self.assertEqual(
            kinds,
            [
                ("value", "%a.1"),
                (":", ":"),
                ("word", "i8"),
                ("=", "="),
                ("word", "const"),
                ("int", "-5"),
                ("locref", "@12"),
                ("word", "call"),
                ("symbol", '@"x y"'),
                ("symbol", "@f"),
                ("label", "^b"),
                ("->", "->"),
            ],
        )

    def test_a_string_holds_escapes(self):
        self.assertEqual(
            [t.text for t in tokens(r'@"a\"b\\" "c"')], [r'@"a\"b\\"', '"c"']
        )

    def test_functions_and_their_ops(self):
        functions = read(LOOP)
        self.assertEqual(list(functions), ["@sum", '@"two words"'])
        s = functions["@sum"]
        self.assertEqual((s.params, s.results), (("i32",), ("i32",)))
        self.assertEqual(
            s.ops,
            (
                Op("const", ("0",), (), ("i32",), ()),
                Op("br", (), (), (), (("i32", "i32"),)),
                Op("add", ("nsw",), ("i32", "i32"), ("i32",), ()),
                Op("const", ("1",), (), ("i32",), ()),
                Op("add", ("nsw",), ("i32", "i32"), ("i32",), ()),
                Op("br", (), (), (), (("i32", "i32"),)),
                Op("icmp", ("sge",), ("i32", "i32"), ("i1",), ()),
                Op("cond_br", (), ("i1",), (), (("i32",), ())),
                Op("ret", (), ("i32",), (), ()),
            ),
        )
        t = functions['@"two words"']
        self.assertEqual(t.results, ("i8", "i64"))
        self.assertEqual(t.ops[2], Op("call", ("@sum",), ("i32",), ("i32",), ()))
        self.assertEqual(
            t.ops[3], Op("call", ('@"two words"',), ("i8",), ("i8", "i64"), ())
        )
        self.assertEqual(t.callees(), {"@sum", '@"two words"'})
        self.assertEqual(t.ops[4], Op("ret", (), ("i8", "i64"), (), ()))

    def test_a_signature_keeps_its_types_and_skips_its_markers(self):
        f = read(
            "func export @f(%c: i8 sext, %n: i32) -> i8 zext, i1 {\n^e:\n  ret %c @0\n}\n\n"
            "func @g(...) {\n^e:\n  ret @0\n}\n\nlocs {\n}\n"
        )
        self.assertEqual(
            (f["@f"].params, f["@f"].results), (("i8", "i32"), ("i8", "i1"))
        )
        self.assertEqual(f["@f"].ops, (Op("ret", (), ("i8",), (), ()),))
        self.assertEqual(f["@g"].params, ())
        self.assertEqual([t.kind for t in tokens("(%a: i8, ...)")][-2:], ["...", ")"])

    def test_a_module_without_functions(self):
        self.assertEqual(read("locs {\n}\n"), {})

    def test_module_targets_leave_the_function_paths_intact(self):
        text = (
            'target "host"\nmodule @device() {\n target "device"\n'
            "func @f() {\n^e:\n  ret @0\n}\n}\nlocs { @0 = unknown }\n"
        )
        self.assertEqual(list(read(text)), ["@device::@f"])

    def test_nested_modules_hold_their_own_functions(self):
        text = (
            "dialects toy\n\n"
            "func @g() {\n^e:\n  ret @0\n}\n\n"
            "module @dev() {\n  dialects toy\n\n"
            "  func @g(%a: i8) {\n  ^e:\n    call @k %a @0\n    ret @0\n  }\n\n"
            '  module @"in::ner"() {\n'
            "    func @k() {\n    ^e:\n      call @g @0\n      ret @0\n    }\n\n"
            "  }\n\n  module @empty() {\n  }\n\n}\n\n"
            "func @h() {\n^e:\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        )
        functions = read(text)
        self.assertEqual(
            list(functions), ["@g", "@dev::@g", '@dev::@"in::ner"::@k', "@h"]
        )
        self.assertEqual(functions["@g"].params, ())
        self.assertEqual(functions["@dev::@g"].params, ("i8",))
        self.assertEqual(functions["@dev::@g"].callees(), {"@dev::@k"})
        inner = functions['@dev::@"in::ner"::@k']
        self.assertEqual(inner.scope, '@dev::@"in::ner"::')
        self.assertEqual(inner.callees(), {'@dev::@"in::ner"::@g'})

    def test_a_data_layout_is_skipped(self):
        text = (
            "dialects toy\n\n"
            "layout memory(1, unit(8), pointer(32), little), "
            "memory(2, unit(16), pointer(64), big, align(4), nonintegral)\n\n"
            "func @f(%p: ptr(1)) {\n^e:\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        )
        self.assertEqual(read(text)["@f"].params, ("ptr(1)",))

    def test_an_aggregate_is_skipped(self):
        text = (
            "aggregate @pair() memory(0) size(16) align(8) field(0, i64) "
            "field(8, ptr(1), 2) {\n}\n\n"
            "func @f(%p: ptr) {\n^e:\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        )
        self.assertEqual(list(read(text)), ["@f"])

    def test_a_global_is_skipped(self):
        text = (
            "global @g() size(16) align(8) const export addr(@g) units(1, 2) "
            "zeros(6) {\n}\n\n"
            "func @f(%p: ptr) {\n^e:\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        )
        self.assertEqual(list(read(text)), ["@f"])

    def test_an_external_declaration_is_skipped(self):
        text = (
            "extern @printf(%fmt: ptr, %c: i8 sext, ...) -> i32 zext {\n}\n\n"
            "extern nocallback @va(...) {\n}\n\n"
            "module @dev() {\n  extern @g() -> i1, i8 sext {\n  }\n\n}\n\n"
            "func @f(%p: ptr) {\n^e:\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        )
        self.assertEqual(list(read(text)), ["@f"])

    def test_a_global_sits_beside_the_core_words_it_shares(self):
        # `alloca`'s kind `global` and the op `const` are words of a
        # function's ops, not items (#49 Q4).
        text = (
            "global @g() size(4) align(4) const units(1, 0, 0, 0) {\n}\n\n"
            "func @f() -> i32 {\n^e:\n  %p: ptr = alloca global i32 @0\n"
            "  %c: i32 = const 1 @0\n  ret %c @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        )
        self.assertEqual(list(read(text)), ["@f"])
        self.assertEqual(
            [op.name for op in read(text)["@f"].ops], ["alloca", "const", "ret"]
        )

    def test_texts_it_cannot_read(self):
        for text, needle in [
            ("func @f() {\n^e:\n  ret %x @0\n}\nlocs {\n}\n", "%x is not defined"),
            ("struct @g() {\n}\nlocs {\n}\n", "an item of kind struct"),
            ("module @m() {\n  func @f() {\n", "the end: expected }"),
            ("module @m() {\n", "the end: expected }"),
            ("aggregate @a() memory(0) size(1) align(1) {\n", "the end: expected }"),
            ("extern @g(%a: i8 sext) {\n", "the end: expected }"),
            ("layout memory(1, unit(8)", "an entry of the data layout does not end"),
            ("func @f() {\n^e:\n  ret @0\n}\n", "expected word"),
            ("locs {\n}\nfunc", "text after the location table"),
            ('func @"f() {\n', "a string does not end"),
            ("func @f() {\n^e:\n  x {\n  } @0\n}\nlocs {\n}\n", "an op with a region"),
            (
                "func @f(%a: i8) {\n^e:\n  %a: i8 = const 1 @0\n  ret @0\n}\nlocs {\n}\n",
                "defines a value twice",
            ),
            ("func @f() { $ }", "cannot read '$'"),
        ]:
            with self.subTest(text=text):
                with self.assertRaises(TextError) as e:
                    read(text)
                self.assertIn(needle, str(e.exception))


class TopLevelItems(unittest.TestCase):
    def test_root_items_keep_source_order_and_signature_details(self):
        text = """extern @first() { }
global @before() size(8) align(8) addr(@first) { }
func @start() {
^e:
  ret @0
}
module @"dev::ice"() {
  extern @first(%x: i64) { }
  extern @nested() { }
  global @before() size(1) align(1) units(99) { }
  func @start(%x: i64) {
  ^e:
    ret @0
  }
}
extern nocallback @"last::decl"(%x: i8 sext, ...) -> i8 zext { }
global @after() size(2) align(1) units(1, 2) { }
func export @"last::func"(%x: i8 sext) -> i8 zext {
^e:
  ret %x @0
}
locs { @0 = unknown }
"""
        module = koantext.read_top_level(text)
        self.assertEqual(
            [f.symbol for f in module.functions], ["@start", '@"last::func"']
        )
        self.assertEqual(module.functions[0].params, ())
        last = module.functions[1]
        self.assertTrue(last.exported)
        self.assertEqual(
            (last.param_attrs, last.result_attrs), ((("sext",),), (("zext",),))
        )
        self.assertEqual(list(module.declarations), ["@first", '@"last::decl"'])
        self.assertEqual(module.declarations["@first"].params, ())
        decl = module.declarations['@"last::decl"']
        self.assertTrue(decl.variadic)
        self.assertTrue(decl.nocallback)
        self.assertEqual(decl.params, (("%x", "i8"),))
        self.assertEqual(
            (decl.param_attrs, decl.result_attrs), ((("sext",),), (("zext",),))
        )
        self.assertEqual(
            module.globals,
            {
                "@before": ("size(8)", "align(8)", "addr(@first)"),
                "@after": ("size(2)", "align(1)", "units(1, 2)"),
            },
        )
        self.assertEqual(list(module.globals), ["@before", "@after"])
        functions, declarations = koantext.read_items(text)
        self.assertEqual(
            list(functions), ["@start", '@"dev::ice"::@start', '@"last::func"']
        )
        self.assertEqual(
            declarations,
            {"@first", '@"dev::ice"::@first', '@"dev::ice"::@nested', '@"last::decl"'},
        )

    def test_a_root_without_items_can_still_hold_nested_items(self):
        nested = (
            "module @m() { extern @e() { } "
            "global @g() size(0) align(1) { } "
            "func @f() { ^e: ret @0 } } locs { @0 = unknown }"
        )
        for text in ("locs { }", nested):
            with self.subTest(text=text):
                module = koantext.read_top_level(text)
                self.assertEqual(module.functions, ())
                self.assertEqual(module.declarations, {})
                self.assertEqual(module.globals, {})

    def test_unreadable_nested_items_and_trailing_text_still_fail(self):
        for text, why in (
            ("module @m() { unexpected @f() { } } locs { }", "an item of kind"),
            ("locs { } trailing", "text after the location table"),
        ):
            with self.subTest(text=text), self.assertRaisesRegex(TextError, why):
                koantext.read_top_level(text)


if __name__ == "__main__":
    unittest.main()
