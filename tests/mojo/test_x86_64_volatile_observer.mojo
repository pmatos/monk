"""A separately linked observer receives the actual volatile access and stack lifetime."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_x86_64.build import build
from monk_x86_64.files import write_file
from monk_x86_64.program import compile
from monk_x86_64.tools import run as run_tool

from common import parse_ok
from x86_64_run import fresh_dir, run, why


comptime ACCESS = """func @access(%v: i8) -> i8, i8 {
^entry:
  %p: ptr = alloca stack i8 3 align(4) @0
  store nonatomic volatile %v, %p @0
  %reply: i8 = load nonatomic volatile %p @0
  %actual: i8 = load nonatomic %p @0
  ret %reply, %actual @0
}
locs {
  @0 = unknown
}
"""

comptime OBSERVER = """#include <assert.h>
#include <stddef.h>
#include <stdint.h>
struct site { uint64_t function, index; uint32_t write, memory, type, a, b; };
_Static_assert(sizeof(struct site) == 40 && offsetof(struct site, b) == 32, "descriptor");
static uintptr_t frame;
static const unsigned char *cell;
static uint64_t store_site;
static unsigned visits;
void __monk_world_stack(uintptr_t f, uint32_t memory, uintptr_t p,
                        uint64_t size, uint64_t alignment) {
    assert(!cell && f && !memory && p && size == 3 && alignment == 4);
    frame = f;
    cell = (const unsigned char *)p;
}
unsigned __int128 __monk_world_volatile(const struct site *s, const void *p,
                                        uint64_t lo, uint64_t hi) {
    assert(p == cell && *cell == 3 && (unsigned char)lo == 3 && !hi);
    assert(!s->function && !s->memory && !s->type && s->a == 8);
    if (++visits == 1) { assert(s->write); store_site = s->index; return 0; }
    assert(visits == 2 && !s->write && s->index != store_site);
    return 7;
}
void __monk_world_leave(uintptr_t f) {
    assert(f && f == frame && visits == 2);
    frame = 0;
}
void __monk_world_end(void) { assert(!frame && visits == 2); }
"""


def test_volatile_accesses_use_physical_bytes_and_scripted_load_results() raises:
    var m = parse_ok(ACCESS)
    var ordinary = compile(m)
    var observed = compile(m, True, True)
    assert_false("__monk_volatile_" in ordinary.module)
    assert_false("__monk_world_volatile" in ordinary.module)
    assert_true("__monk_volatile_0_" in observed.module)
    assert_true("\tcall\t__monk_world_volatile\n" in observed.module)
    # Each site tells the harness's tracer its direction and width up front.
    assert_true("_access, 257\n__monk_volatile_0_" in observed.module)
    assert_true("_access, 1\n__monk_volatile_0_" in observed.module)

    var dir = fresh_dir("volatile-observer")
    var c_path = String(dir, "/observer.c")
    var observer = String(dir, "/observer.o")
    var exe = String(dir, "/run")
    write_file(c_path, OBSERVER)
    run_tool(
        "gcc", ["gcc", "-O0", "-c", c_path, "-o", observer], String(dir, "/gcc")
    )
    try:
        _ = build(m, exe, True, observer)
    except err:
        raise Error(why(err))
    var ran = run(exe, ["@access", "3"])
    assert_equal(ran.status, 0)
    assert_equal(ran.stderr, "")
    assert_equal(ran.stdout, '{"values":["7","3"]}\n')


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
