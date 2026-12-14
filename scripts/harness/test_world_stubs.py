"""The native world stubs select the actual declaration and call-site types."""

import struct
import tempfile
import unittest
from pathlib import Path

import corpus
import world_mutations
import world_observations
import world_plan
import world_script
import world_stubs
import world_symbols
from native_ends import Function
from native_symbols import Executable

TOP_LEVEL = """module @device() {
  extern @foreign(%x: i64) -> i64 { }
  global @data() size(1) align(1) units(99) { }
  func export @"cb::name"(%x: i64) -> i64 {
  ^e:
    %r: i64 = call @foreign %x @0
    ret %r @0
  }
  func @nested_only() {
  ^e:
    ret @0
  }
}
extern @unused() { }
extern nocallback @foreign(%x: i8 sext) -> i8 zext { }
global @data() size(16) align(8) addr(@foreign) addr(@"cb::name", 7) { }
func @first(%x: i8) -> i8 {
^e:
  %r: i8 = call @foreign %x @0
  ret %r @0
}
func export @"cb::name"(%x: i8 sext) -> i8 zext {
^e:
  ret %x @0
}
locs { @0 = unknown }
"""


class Stubs(unittest.TestCase):
    def test_variadic_sites_get_distinct_signatures_and_skip_device_items(self):
        src = (
            Path(__file__).resolve().parents[2]
            / "tests/koan/canonical/extern-calls.koan"
        )
        found = world_stubs.calls(src.read_text())
        vs = [s for s in found.values() if s.name == b"variadic"]
        self.assertEqual({s.extras for s in vs}, {(), ("i8", "i32")})
        self.assertEqual(
            {s.label for s in vs},
            {
                "__monk_world_call_7661726961646963_v",
                "__monk_world_call_7661726961646963_v69382c693332",
            },
        )
        fixed = found["__monk_world_call_6669786564"]
        self.assertEqual(fixed.results, ("i16",))
        self.assertEqual(fixed.result_attrs, (("zext",),))

    def test_symbol_escapes_use_the_underlying_utf8_bytes(self):
        self.assertEqual(
            world_stubs.name_bytes(r'@"λ\u{0}\n\t\"\\"'), 'λ\x00\n\t"\\'.encode()
        )
        self.assertEqual(world_stubs.name_bytes('@""'), b"")


class Addresses(unittest.TestCase):
    def test_a_taken_address_gets_its_stub_or_a_variadic_trap(self):
        src = (
            Path(__file__).resolve().parents[2]
            / "tests/koan/canonical/indirect-extern.koan"
        )
        text = src.read_text()
        found = world_stubs.calls(text)
        self.assertEqual(
            set(found),
            {
                "__monk_world_call_616273",
                "__monk_world_addr_7673756d",
                "__monk_world_call_7673756d_v693634",
            },
        )
        self.assertEqual(found["__monk_world_call_616273"].operands, ("i32",))
        site = found["__monk_world_call_7673756d_v693634"]
        self.assertEqual((site.operands, site.extras), (("i32", "i64"), ("i64",)))
        code = world_stubs.source(text)
        self.assertIn("void __monk_world_addr_7673756d(void) {", code)
        self.assertIn(
            'monk_world_error("the canonical address of variadic declaration @vsum',
            code,
        )

    def test_an_initializer_address_gets_its_stub_or_a_variadic_trap(self):
        text = (
            "extern @f(%x: i32) -> i32 {\n}\n\nextern @v(%n: i32, ...) -> i64 {\n}\n\n"
            "global @t() size(16) align(8) addr(@f) addr(@v) {\n}\n\n"
            "func @g() {\n^e:\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        )
        found = world_stubs.calls(text)
        self.assertEqual(set(found), {"__monk_world_call_66", "__monk_world_addr_76"})
        self.assertEqual(found["__monk_world_call_66"].operands, ("i32",))

    def test_a_trap_spells_its_name_in_ascii(self):
        text = (
            'extern @"a \\u{3bb}?"(%n: i32, ...) -> i64 {\n}\n\n'
            'func @g() -> ptr {\n^e:\n  %p: ptr = funcaddr @"a \\u{3bb}?" @0\n'
            "  ret %p @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        )
        code = world_stubs.source(text)
        code.encode("ascii")
        self.assertIn("declaration @a \\316\\273\\077 was called", code)

    def test_a_variadic_site_needs_the_fixed_prefix_and_the_results(self):
        head = "extern @v(%n: i32, ...) -> i64 {\n}\n\nfunc @g(%x: i64) -> i64 {\n"
        body = "^e:\n  %p: ptr = funcaddr @v @0\n  %n: i32 = const 1 @0\n"
        tail = "  ret %r @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        sites = [
            "  %r: i64 = call_indirect params(i64) results(i64) %p, %x @0\n",
            "  %r: i64 = call_indirect params(i32) results(i64) %p, %n @0\n",
            (
                "  %q: i32 = call_indirect params(i32) results(i32) %p, %n @0\n"
                "  %r: i64 = const 0 @0\n"
            ),
        ]
        labels = [set(world_stubs.calls(head + body + s + tail)) for s in sites]
        self.assertEqual(labels[0], {"__monk_world_addr_76"})
        self.assertEqual(labels[1], {"__monk_world_addr_76", "__monk_world_call_76_v"})
        self.assertEqual(labels[2], {"__monk_world_addr_76"})


class CallbackArguments(unittest.TestCase):
    def test_a_pointer_without_provenance_is_a_callback_argument(self):
        module = (
            "func export @g(%p: ptr) {\n^e:\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
        )
        code = world_plan.source("callback @g ptr(none, 0)\nanswer\n", "r", module)
        self.assertIn("monk_callback_0", code)


class CallbackExports(unittest.TestCase):
    def test_only_module_functions_exported_in_the_linked_image_are_public(self):
        module = (
            "func @internal() {\n^e:\n  ret @0\n}\n"
            'func export @"café"() {\n^e:\n  ret @0\n}\n'
            "locs { @0 = unknown }\n"
        )
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / "regions"
            image = Executable(Path(work) / "module")
            image.module_symbols = [
                ("internal", 0, "t", "FUNC", ".text"),
                ("__funk_sym_636166c3a9", 16, "T", "FUNC", ".text"),
            ]
            image.linked_symbols = [
                ("internal", 4096, "t", "FUNC", ".text"),
                ("__funk_sym_636166c3a9", 4112, "T", "FUNC", ".text"),
                ("host", 4128, "T", "FUNC", ".text"),
            ]
            world_symbols.write(output, module, image)
            records = struct.iter_unpack("<6Q", output.read_bytes())
            self.assertEqual([(r[1], r[5]) for r in records], [(4096, 0), (4112, 1)])
            with self.assertRaisesRegex(ValueError, "exported functions"):
                world_symbols.write(
                    output, module.replace("func export", "func"), image
                )
            with self.assertRaisesRegex(ValueError, "exported functions"):
                world_symbols.write(
                    output,
                    module.replace("func @internal", "func export @internal"),
                    image,
                )


class TopLevelWorld(unittest.TestCase):
    def test_stubs_use_only_the_root_declaration_and_its_calls(self):
        found = world_stubs.calls(TOP_LEVEL)
        self.assertEqual(list(found), ["__monk_world_call_666f726569676e"])
        (stub,) = found.values()
        self.assertEqual(stub.operands, ("i8",))
        self.assertEqual(stub.results, ("i8",))
        self.assertEqual(stub.result_attrs, (("zext",),))
        self.assertTrue(stub.nocallback)

    def test_callbacks_keep_the_root_function_ordinal(self):
        code = world_plan.source('callback @"cb::name" 7\nanswer\n', "r", TOP_LEVEL)
        self.assertIn("monk_callback_1", code)
        self.assertNotIn("monk_callback_2", code)
        with self.assertRaisesRegex(ValueError, "unknown callback @nested_only"):
            world_plan.source("callback @nested_only\nanswer\n", "r", TOP_LEVEL)

    def test_regions_keep_root_item_ordinals_and_initializer_targets(self):
        callback = "__funk_sym_63623a3a6e616d65"
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / "regions"
            image = Executable(Path(work) / "module")
            image.module_symbols = [
                ("first", 0, "t", "FUNC", ".text"),
                (callback, 16, "T", "FUNC", ".text"),
            ]
            image.linked_symbols = [
                ("first", 4096, "t", "FUNC", ".text"),
                (callback, 4112, "T", "FUNC", ".text"),
            ]
            image.functions = (
                Function("first", 4096),
                Function(callback, 4112),
                Function("foreign", 4128),
            )
            world_symbols.write(output, TOP_LEVEL, image)
            self.assertEqual(
                list(struct.iter_unpack("<6Q", output.read_bytes())),
                [
                    (0, 4096, 0, 0, 1, 0),
                    (0, 4112, 0, 0, 1, 1),
                    (1, 0, 0, 16, 8, 0),
                    (2, 1, 4128, 0, 0, 0),
                    (3, 0, 0, 2, 1, 0),
                    (3, 0, 8, 0, 1, 7),
                ],
            )


class Script(unittest.TestCase):
    def test_answers_keep_pointer_arguments_and_ordered_actions(self):
        answers = world_script.read(
            "# ignored\r\nanswer\tptr(0, -3) -7\nalloc 0 4 2\n"
            "store 0 0 0x07 frag(0,00,-01,0) poison\nanswer\nfree 0\n"
        )
        self.assertEqual(answers[0].words, ("ptr(0, -3)", "-7"))
        self.assertEqual(
            answers[0].actions,
            [
                {"kind": "alloc", "memory": 0, "size": 4, "align": 4},
                {
                    "kind": "store",
                    "handle": 0,
                    "offset": 0,
                    "units": ["0x7", "frag(0,0,-1,0)", "poison"],
                },
            ],
        )
        self.assertEqual(
            answers[1], world_script.Answer((), [{"kind": "free", "handle": 0}])
        )

    def test_type_directed_reply_bits(self):
        for ty, word, bits in [
            ("i8", "-1", 255),
            ("i1", "true", 1),
            ("f64", "-0.0", 1 << 63),
            ("f32", "0x7fa12345", 0x7FA12345),
            ("i128", "poison", 0),
        ]:
            self.assertEqual(world_script.scalar_bits(ty, word), bits)
        with self.assertRaises(ValueError):
            world_script.scalar_bits("i8", "255")

    def test_malformed_actions_cannot_reach_the_native_builder(self):
        for s in (
            "alloc 0 1 0",
            "answer\nfree -1",
            "answer\nstore 0 a 0x2",
            "answer\nwrite 0 3",
            "answer\nstore 0 1 unknown",
        ):
            with self.subTest(s=s), self.assertRaises(ValueError):
                world_script.read(s)


class Observations(unittest.TestCase):
    def test_suspended_callback_keeps_its_observed_inner_calls_on_a_signal(self):
        report = (
            "call 0 66\nresponse 0\npost\ncallback 67\ninvoke\n"
            "call 1 68\nresponse 1\npost\nend 1\n"
        )
        script = "callback @g\nanswer\nanswer\n"
        trace, _ = world_observations.read(report, script, stopped=True)
        (outer,) = trace
        (callback,) = outer["callbacks"]
        self.assertEqual(callback["callee"], "g")
        self.assertEqual(callback["trace"][0]["event"]["callee"], "h")
        self.assertNotIn("returned", callback)
        with self.assertRaises(ValueError):
            world_observations.read(report, script)
        with self.assertRaises(ValueError):
            world_observations.read(
                report.replace("invoke\n", ""), script, stopped=True
            )

    def test_callback_requests_and_answers_have_separate_counters(self):
        report = (
            "call 0 66\nresponse 0\npost\ncallback 672073\ninvoke\n"
            "back\nresume\nresponse 1\npost\nend 0\nreturn 1 2\n"
        )
        script = 'callback @"g s"\nanswer\n'
        trace, escaped = world_observations.read(report, script)
        self.assertEqual(escaped, ())
        self.assertEqual(
            trace[0]["callbacks"][0]["returned"], {"values": [], "seen": []}
        )
        for malformed in (
            report.replace("response 1", "response 0"),
            report.replace("return 1 2", "return 2 2"),
            report.replace("672073", "67"),
        ):
            with self.subTest(malformed=malformed), self.assertRaises(ValueError):
                world_observations.read(malformed, script)

    def test_a_broken_promise_ends_at_the_typed_request(self):
        report = "call 0 66\nresponse 0\npost\ncallback 67\nnocallback\n"
        script = "callback @g\n"
        trace, _ = world_observations.read(report, script, nocallback=True)
        self.assertEqual(trace[0]["callbacks"][0]["callee"], "g")
        self.assertNotIn("returned", trace[0]["callbacks"][0])
        for bad in (report + "end 0\n", report.replace("nocallback", "invoke")):
            with self.assertRaises(ValueError):
                world_observations.read(bad, script, nocallback=True)

    def test_a_signal_after_a_call_preserves_the_observed_prefix(self):
        report = "call 0 66\nresponse 0\npost\nend 0\n"
        trace, _ = world_observations.read(report, "answer\n", stopped=True)
        self.assertEqual(trace[0]["event"]["callee"], "f")
        self.assertEqual(trace[0]["answer"]["values"], [])
        self.assertEqual(
            world_observations.read("", "answer\n", stopped=True), ((), ())
        )
        with self.assertRaises(ValueError):
            world_observations.read(
                report.replace("end 0\n", ""), "answer\n", stopped=True
            )


class Mutations(unittest.TestCase):
    def test_each_planted_error_changes_its_fixture_once(self):
        root = Path(__file__).resolve().parents[2] / "tests/koan"
        modules = {m.name: m for m in corpus.load(root).modules}
        for m in world_mutations.MUTATIONS:
            module = modules[m.fixture]
            text = module.path.read_text(encoding="utf-8")
            (test,) = [t for t in module.tests if t.func == m.func and t.world]
            self.assertTrue(m.old or m.world, m)
            if m.old:
                self.assertNotEqual(world_mutations.mutate(text, m), text)
            if m.world is not None:
                self.assertNotEqual(m.world, test.world)
        with self.assertRaises(ValueError):
            world_mutations.mutate("", world_mutations.MUTATIONS[0])

    def test_a_native_failure_is_not_a_catch(self):
        class Fake:
            unavailable = None

            def __init__(self, result):
                self.result = result

            def native(self, args):
                return self.result

        broken = world_mutations.Observed(Fake("invalid native world report"))
        broken.native(())
        self.assertFalse(broken.judged())
        self.assertFalse(world_mutations.Observed(Fake(None)).judged())
        ran = world_mutations.Observed(Fake(object()))
        ran.native(())
        self.assertTrue(ran.judged())
