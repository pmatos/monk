"""The native world passes aggregates by value as monk does (#53's stage 8)."""

import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import koantext
import world_aggregates as agg
import world_callbacks
import world_stubs

LAYOUTS = """layout memory(1, unit(16), pointer(32), little)

aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, i64) {
}

aggregate @mix() memory(0) size(16) align(8) field(0, f64) field(8, i32) {
}

aggregate @quad() memory(0) size(16) align(16) field(0, f128) {
}

aggregate @ld() memory(0) size(16) align(16) field(0, float(15, 64)) {
}

aggregate @big() memory(0) size(24) align(8) field(0, i64) field(8, ptr) field(16, i64) {
}

aggregate @gap() memory(0) size(16) align(8) field(8, i64) {
}

aggregate @floats() memory(0) size(8) align(4) field(0, f32, 2) {
}

aggregate @wide() memory(1) size(4) align(2) field(0, i32) {
}

extern @take(%p: ptr byval(@pair), %m: ptr byval(@mix), %b: ptr byval(@big)) -> i64 {
}

extern @make(%x: i64) -> ptr sret(@big) {
}

func export @give(%x: i64) -> ptr sret(@pair) {
^entry:
  %p: ptr = alloca stack i64 2 @0
  ret %p @0
}

func @main() -> i64 {
^entry:
  %x: i64 = const 1 @0
  %p: ptr = call @make %x @0
  %r: i64 = call @take %p, %p, %p @0
  ret %r @0
}

locs {
  @0 = unknown
}
"""

# A C caller that passes real structures to, and takes them back from,
# definitions of the parameters that `world_aggregates.passed` gives.
CALLER = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
struct pair { int64_t a, b; };
struct mix { double a; int32_t b; };
struct big { int64_t a; void *p; int64_t c; };
struct quad { __float128 q; };
struct ld { long double x; };
unsigned char seen[4][24];
int64_t take(int64_t, int64_t, int64_t, int64_t, int64_t, struct pair, struct mix, struct big, struct quad);
struct big make(int64_t);
struct pair pair_back(void);
struct ld ld_back(void);
int main(void) {
    struct pair p = {11, 22};
    struct mix m;
    memset(&m, 0xab, sizeof m);
    m.a = 3.5;
    m.b = 9;
    struct big b = {1, (void *)0x1234, 3};
    struct quad q;
    memset(&q, 0x5a, sizeof q);
    int ok = take(1, 2, 3, 4, 5, p, m, b, q) == 7;
    ok &= !memcmp(seen[0], &p, 16) && !memcmp(seen[1], &m, 16);
    ok &= !memcmp(seen[2], &b, 24) && !memcmp(seen[3], &q, 16);
    struct big r = make(5);
    ok &= r.a == 5 && r.p == b.p && r.c == 3;
    struct pair back = pair_back();
    ok &= back.a == 11 && back.b == 22;
    ok &= ld_back().x == 42.0L;
    puts(ok ? "same" : "different");
    return !ok;
}
"""


def found():
    return agg.layouts(LAYOUTS)


class Classes(unittest.TestCase):
    def test_eightbytes_take_their_fields_classes(self):
        got = found()
        self.assertEqual(got["@pair"].arg, ("int", "int"))
        self.assertEqual(got["@mix"].arg, ("sse", "int"))
        self.assertEqual(got["@quad"].arg, ("sse", "sseup"))
        self.assertEqual(got["@gap"].arg, ("none", "int"))
        self.assertEqual(got["@floats"].arg, ("sse",))

    def test_a_long_double_passes_in_memory_and_comes_back_in_st0(self):
        got = found()["@ld"]
        self.assertIsNone(got.arg)
        self.assertEqual(got.ret, ("x87", "x87up"))

    def test_more_than_two_eightbytes_pass_in_memory(self):
        self.assertIsNone(found()["@big"].arg)

    def test_a_layout_of_other_units_fails_only_where_a_marker_names_it(self):
        got = found()
        self.assertIsInstance(got["@wide"], str)
        with self.assertRaisesRegex(ValueError, "8-bit units"):
            agg.marked(("byval(@wide)",), "byval", got)


class Placement(unittest.TestCase):
    def test_an_aggregate_that_does_not_fit_the_registers_goes_on_the_stack(self):
        pair = found()["@pair"]
        self.assertEqual(agg.place(["i64"] * 4 + [pair], False)[-1], "regs")
        self.assertEqual(
            agg.place(["i64"] * 5 + [pair, "i64"], False),
            ["regs", "regs", "regs", "regs", "regs", "stack", "regs"],
        )
        self.assertEqual(agg.place(["i64"] * 4 + [pair], True)[-1], "stack")


class Stubs(unittest.TestCase):
    def test_a_marked_declaration_gets_its_layouts(self):
        stubs = {s.name: s for s in world_stubs.calls(LAYOUTS).values()}
        self.assertEqual(stubs[b"make"].sret.name, "@big")
        self.assertEqual(
            [b and b.name for b in stubs[b"take"].byvals], ["@pair", "@mix", "@big"]
        )

    def test_the_world_gets_the_slot_then_each_copy(self):
        text = world_stubs.source(LAYOUTS)
        self.assertIn(
            '{"ptr", slot, monk_prov_slot_tag()},\n        {"i64", a0, 0},', text
        )
        self.assertIn('{"ptr", (uintptr_t)copy2, tag2},', text)
        self.assertIn("__monk_prov_byval(1, tag1, (uintptr_t)copy1, 16);", text)

    @unittest.skipUnless(shutil.which("gcc"), "needs gcc")
    def test_the_generated_c_compiles_as_the_world_builds_it(self):
        module = koantext.read_top_level(LAYOUTS)
        give = next(f for f in module.functions if f.symbol == "@give")
        wrapper = world_callbacks.wrapper(give, 0, agg.layouts(LAYOUTS, module))
        use = "void use(struct monk_value *a) { monk_callback_0(a, 0); }"
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp, "stubs.c")
            src.write_text(world_stubs.source(LAYOUTS) + "\n".join(wrapper) + use)
            here = Path(__file__).resolve().parent
            run = subprocess.run(
                [
                    "gcc",
                    "-std=gnu17",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-I",
                    str(here),
                    "-c",
                    str(src),
                    "-o",
                    str(Path(tmp, "stubs.o")),
                ],
                capture_output=True,
                check=False,
                text=True,
            )
            self.assertEqual(run.returncode, 0, run.stderr)


def definitions() -> str:
    """Definitions, of the parameters and results that the world's stubs
    use, that record what a C caller of real structures passed."""
    got = found()
    quad = agg.Layout("@quad", 0, 16, 16, ("sse", "sseup"), ("sse", "sseup"))
    types = ("i64",) * 5 + ("ptr",) * 4
    byvals = (None,) * 5 + (got["@pair"], got["@mix"], got["@big"], quad)
    decls, passed = agg.passed("take", types, byvals, False, world_stubs.c_type)
    lines = ["#include <stdint.h>", "#include <string.h>", *decls]
    lines.append("extern unsigned char seen[4][24];")
    params = ", ".join(f"{t} {n}" for p in passed for t, n in p.params)
    lines.append(f"uint64_t take({params}) {{")
    for i, p in enumerate(passed[5:]):
        lines += [f"    memcpy(seen[{i}] + {o}, &{n}, {k});" for o, k, n in p.pieces]
    lines += ["    return 7;", "}"]
    big = got["@big"]
    rtype, decl = agg.returned_type("make_r", big)
    lines += decl
    lines += [f"{rtype} make(uint64_t a) {{", "    unsigned char slot[24];"]
    lines += ["    memset(slot, 0, 24);", "    slot[0] = (unsigned char)a;"]
    lines += ["    slot[9] = 0x12;", "    slot[8] = 0x34;", "    slot[16] = 3;"]
    lines += agg.give_back("make_r", big, "slot")
    lines.append("}")
    for name, by, data in (
        ("pair_back", got["@pair"], "11, 0, 0, 0, 0, 0, 0, 0, 22"),
        ("ld_back", got["@ld"], "0, 0, 0, 0, 0, 0, 0, 0xa8, 0x04, 0x40"),
    ):
        rtype, decl = agg.returned_type(name + "_r", by)
        lines += decl + [f"{rtype} {name}(void) {{"]
        lines.append(f"    static const unsigned char slot[16] = {{{data}}};")
        lines += agg.give_back(name + "_r", by, "slot") + ["}"]
    return "\n".join(lines) + "\n"


VARIADIC = """aggregate @mix() memory(0) size(16) align(8) field(0, i32) field(4, f32) field(8, f64) {
}

aggregate @big() memory(0) size(40) align(8) field(0, i64, 5) {
}

extern @va_sum(%n: i32, ...) -> i64 {
}

func @f(%n: i32, %m: ptr, %d: f64, %b: ptr) -> i64 {
^e:
  %r: i64 = call @va_sum byval(1, @mix) byval(3, @big) %n, %m, %d, %b @0
  ret %r @0
}

locs {
  @0 = unknown
}
"""


class Sites(unittest.TestCase):
    def test_a_marked_extra_operand_names_and_passes_its_layout(self):
        (stub,) = world_stubs.calls(VARIADIC).values()
        # As `tests/mojo/test_x86_64_it_byvalue_va.mojo`'s STUB names it.
        self.assertEqual(
            stub.label,
            "__monk_world_call_76615f73756d_v70747220627976616c28406d6978292c"
            "6636342c70747220627976616c284062696729",
        )
        self.assertEqual(
            [b and b.name for b in stub.byvals], [None, "@mix", None, "@big"]
        )
        text = world_stubs.emit(stub)
        self.assertIn("uint64_t a1_0, double a1_1, double a2,", text)
        self.assertIn('{"ptr", (uintptr_t)copy3, tag3},', text)


class Abi(unittest.TestCase):
    @unittest.skipUnless(shutil.which("gcc"), "needs gcc")
    def test_gcc_passes_real_structures_as_the_stubs_take_them(self):
        with tempfile.TemporaryDirectory() as tmp:
            caller, stubs = Path(tmp, "caller.c"), Path(tmp, "stubs.c")
            caller.write_text(CALLER)
            stubs.write_text(definitions())
            exe = Path(tmp, "abi")
            build = subprocess.run(
                ["gcc", "-std=gnu17", "-O2", str(caller), str(stubs), "-o", str(exe)],
                capture_output=True,
                check=False,
                text=True,
            )
            self.assertEqual(build.returncode, 0, build.stderr)
            run = subprocess.run(
                [str(exe)], capture_output=True, text=True, check=False
            )
            self.assertEqual(run.stdout.strip(), "same")


if __name__ == "__main__":
    unittest.main()
