"""The tests of funk's `lower/stack.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_x86_64.lower import module as lower
from monk_x86_64.lower.stack import Function, Need, needs
from common import parse_ok
from x86_64_common import lowered_needs, shown


def function(
    frame: Int32, calls: List[Tuple[Int, UInt64]], helper_stack: UInt64
) -> Function:
    """The facts of a function with this frame, these calls and this helper
    stack."""
    var f = Function()
    f.frame = frame
    f.calls = calls.copy()
    f.helper_stack = helper_stack
    return f^


def need(bytes: UInt64, unbounded: Bool) -> Need:
    """A need of `bytes`, bounded or not."""
    return Need(bytes, unbounded)


def needs_are(got: List[Need], want: List[Need]) raises:
    """Fails the test unless the needs are `want`."""
    var text = String()
    for n in got:
        text += String(n, " ")
    assert_true(got == want, text)


def test_leaves_and_chains_include_every_frame() raises:
    needs_are(needs(List[Function]()), [])
    needs_are(
        needs([function(0, [], 0), function(4096, [], 0)]),
        [need(16, False), need(4112, False)],
    )
    needs_are(
        needs(
            [
                function(32, [(1, UInt64(0))], 0),
                function(4096, [(2, UInt64(0))], 0),
                function(48, [], 0),
            ]
        ),
        [need(4224, False), need(4176, False), need(64, False)],
    )


def test_a_call_includes_its_emitted_outgoing_bytes() raises:
    for pushed in [UInt64(0), 16, 32, 48, 4096]:
        var got = needs([function(16, [(1, pushed)], 0), function(16, [], 0)])
        assert_equal(got[0], need(64 + pushed, False))


def test_sequential_calls_and_helpers_take_the_maximum_not_the_sum() raises:
    needs_are(
        needs(
            [
                function(
                    0, [(1, UInt64(0)), (2, UInt64(16)), (1, UInt64(0))], 24
                ),
                function(1024, [(3, UInt64(0))], 24),
                function(16, [(3, UInt64(0))], 24),
                function(64, [], 24),
            ]
        ),
        [
            need(1160, False),
            need(1144, False),
            need(136, False),
            need(104, False),
        ],
    )
    assert_equal(
        needs([function(0, [(1, UInt64(0))], 128), function(0, [], 0)])[0],
        need(144, False),
    )


def test_self_and_mutual_cycles_ignore_internal_calls() raises:
    needs_are(
        needs(
            [
                function(
                    32, [(0, UInt64(0)), (1, UInt64(0)), (0, UInt64(4096))], 0
                ),
                function(256, [], 0),
            ]
        ),
        [need(320, True), need(272, False)],
    )
    needs_are(
        needs(
            [
                function(32, [(1, UInt64(4096))], 0),
                function(48, [(0, UInt64(0)), (2, UInt64(16))], 0),
                function(16, [], 0),
            ]
        ),
        [need(48, True), need(112, True), need(32, False)],
    )


def test_a_tail_cycle_replaces_the_frame() raises:
    var f = function(32, [], 0)
    f.tails.append(1)
    var g = function(4096, [], 0)
    g.tails.append(0)
    needs_are(needs([f^, g^]), [need(4112, False), need(4112, False)])
    var self_tail = function(32, [], 0)
    self_tail.tails.append(0)
    needs_are(needs([self_tail^]), [need(48, False)])


def test_a_tail_edge_does_not_hide_a_growing_cycle() raises:
    var f = function(32, [], 0)
    f.tails.append(1)
    var g = function(48, [(0, UInt64(0))], 0)
    needs_are(needs([f^, g^]), [need(64, True), need(64, True)])


def test_a_tail_edge_to_an_unbounded_function_stays_unbounded() raises:
    var f = function(32, [], 0)
    f.tails.append(1)
    var g = function(16, [], 0)
    g.unbounded = True
    needs_are(needs([f^, g^]), [need(48, True), need(32, True)])


def test_recursive_reachability_does_not_affect_disconnected_functions() raises:
    needs_are(
        needs(
            [
                function(16, [(2, UInt64(0)), (1, UInt64(0))], 0),
                function(4096, [(1, UInt64(0))], 0),
                function(0, [], 0),
                function(0, [(2, UInt64(0))], 0),
            ]
        ),
        [need(4144, True), need(4112, True), need(16, False), need(32, False)],
    )


def test_allocas_add_to_their_function_and_a_loop_makes_it_unbounded() raises:
    var f = function(16, [(1, UInt64(0))], 0)
    f.allocas = 4096
    var g = function(16, [], 0)
    g.unbounded = True
    needs_are(
        needs([f^, g^, function(16, [(0, UInt64(0))], 0)]),
        [need(4096 + 64, True), need(32, True), need(4096 + 96, True)],
    )
    var h = function(0, [], 0)
    h.allocas = UInt64.max
    needs_are(needs([h^]), [need(UInt64.max, False)])


def test_a_known_callback_frame_remains_in_the_minimum_of_transitive_foreign_calls() raises:
    var entry = function(16, [(1, UInt64(16))], 0)
    var foreign = function(32, [], 0)
    foreign.foreign_stack = 136
    foreign.callback_stack = 24
    var callback = function(1024 * 1024, [(3, UInt64(16))], 0)
    callback.callback_target = True
    var leaf = function(4096, [], 0)
    var private = function(2 * 1024 * 1024, [], 0)
    var functions: List[Function] = [
        entry^,
        foreign^,
        callback^,
        leaf^,
        private^,
    ]
    var got = needs(functions)
    var callback_need = UInt64(1024 * 1024 + 16 + 16 + 4096 + 16)
    assert_equal(got[2], need(callback_need, False))
    assert_equal(got[1], need(48 + 24 + callback_need, True))
    assert_equal(got[0], need(32 + 16 + got[1].bytes, True))
    functions[1].callback_stack = 0
    got = needs(functions)
    assert_equal(got[1], need(48 + 136, True))
    assert_equal(got[0], need(32 + 16 + 48 + 136, True))


def test_nested_distinct_callback_frames_accumulate_before_repeated_reentry() raises:
    var entry = function(0, [], 0)
    entry.callback_stack = 8
    var outer = function(1024, [(2, UInt64(0))], 0)
    outer.callback_target = True
    var nested = function(2048, [], 0)
    nested.callback_stack = 8
    var last = function(4096, [], 0)
    last.callback_target = True
    var other = function(1024, [], 0)
    other.callback_target = True
    var got = needs([entry^, outer^, nested^, last^, other^])
    assert_equal(got[0], need(16 + 8 + 1040 + 2064 + 8 + 4112, True))


def test_stack_arithmetic_saturates() raises:
    needs_are(
        needs(
            [
                function(Int32.min, [(1, UInt64.max)], 0),
                function(16, [], 0),
                function(16, [], UInt64.max),
            ]
        ),
        [need(UInt64.max, False), need(32, False), need(UInt64.max, False)],
    )


def test_a_long_chain_and_a_long_cycle_are_sized_on_a_small_stack() raises:
    var n = 100_000
    var functions = List[Function]()
    for next in range(1, n + 1):
        functions.append(function(16, [(next, UInt64(0))], 0))
    functions.append(function(16, [], 0))
    var chain = needs(functions)
    assert_equal(chain[0], need(32 * (UInt64(n) + 1), False))
    assert_equal(chain[n], need(32, False))
    functions[n].calls.append((0, UInt64(0)))
    for x in needs(functions):
        assert_equal(x, need(32, True))


def joined(items: List[String]) -> String:
    """The items, separated by `, `."""
    var out = String()
    for i in range(len(items)):
        if i > 0:
            out += ", "
        out += items[i]
    return out^


def test_emitted_calls_count_register_overflow_and_i128_alignment() raises:
    var cases: List[Tuple[String, UInt64, UInt64]] = [
        (String("i64, i64, i64, i64, i64, i64"), UInt64(0), UInt64(48)),
        (String("i64, i64, i64, i64, i64, i64, i64"), UInt64(16), UInt64(64)),
        (
            String("i64, i64, i64, i64, i64, i64, i64, i64"),
            UInt64(16),
            UInt64(64),
        ),
        (
            String("i64, i64, i64, i64, i64, i64, i64, i64, i64"),
            UInt64(32),
            UInt64(80),
        ),
        (String("i128, i128, i128"), UInt64(0), UInt64(48)),
        (String("i128, i128, i128, i128"), UInt64(16), UInt64(64)),
        (String("i64, i64, i64, i64, i64, i128, i64"), UInt64(16), UInt64(64)),
        (
            String("i64, i64, i64, i64, i64, i64, i64, i128"),
            UInt64(32),
            UInt64(80),
        ),
        (
            String("i128, i128, i128, i64, i128, i64, i128"),
            UInt64(64),
            UInt64(96),
        ),
    ]
    for c in cases:
        var types = c[0].split(", ")
        var params = List[String]()
        var args = List[String]()
        for i in range(len(types)):
            params.append(String("%p", i, ": ", types[i]))
            args.append(String("%p", i))
        var text = String(
            "func @g(",
            joined(params),
            ") {\n^entry:\n  ret @0\n}\n\n",
            "func @f(",
            joined(params),
            ") {\n^entry:\n  call @g ",
            joined(args),
            " @0\n  ret @0\n}\n\n",
            "locs {\n  @0 = unknown\n}\n",
        )
        assert_equal(
            lowered_needs(text)[1], need(2 * (16 + c[2]) + c[1], False), c[0]
        )


def test_result_area_addresses_shift_integer_arguments_and_pairs() raises:
    var params = "%a: i64, %b: i64, %c: i64, %d: i64, %x: i128"
    var cases: List[Tuple[String, String, String, UInt64]] = [
        (String("i128"), String("%x"), String("%r: i128"), UInt64(160)),
        (
            String("i128, i64"),
            String("%x, %a"),
            String("%r: i128, %s: i64"),
            UInt64(224),
        ),
        (
            String("i64, i128, i1"),
            String("%a, %x, %t"),
            String("%r: i64, %s: i128, %u: i1"),
            UInt64(256),
        ),
    ]
    for c in cases:
        var text = String(
            "func @g(",
            params,
            ") -> ",
            c[0],
            " {\n^entry:\n  %t: i1 = const true @0\n  ",
            "ret ",
            c[1],
            " @0\n}\n\n",
            "func @f(",
            params,
            ") {\n^entry:\n  ",
            c[2],
            " = call @g %a, %b, %c, %d, %x @0\n  ",
            "ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
        )
        assert_equal(lowered_needs(text)[1], need(c[3], False), c[0])
    var params6 = "%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64"
    var counts: List[Tuple[Int, UInt64, UInt64]] = [
        (0, UInt64(0), UInt64(48)),
        (1, UInt64(0), UInt64(64)),
        (2, UInt64(0), UInt64(64)),
        (3, UInt64(16), UInt64(112)),
        (9, UInt64(16), UInt64(208)),
    ]
    for c in counts:
        var count = c[0]
        var results = joined(List[String](length=count, fill="i64"))
        var signature = String() if count == 0 else String(" -> ", results)
        var returned = joined(List[String](length=count, fill="%a"))
        var names = List[String]()
        for i in range(count):
            names.append(String("%r", i, ": i64"))
        var defs = String() if count == 0 else String(joined(names), " = ")
        var text = String(
            "func @g(",
            params6,
            ")",
            signature,
            " {\n^entry:\n  ret ",
            returned,
            " @0\n}\n\n",
            "func @f(",
            params6,
            ") {\n^entry:\n  ",
            defs,
            "call @g %a, %b, %c, %d, %e, %f @0\n  ret @0\n}\n\n",
            "locs {\n  @0 = unknown\n}\n",
        )
        var callee_frame: UInt64 = 64 if count >= 3 else 48
        assert_equal(
            lowered_needs(text)[1],
            need(16 + c[2] + c[1] + 16 + callee_frame, False),
        )


def test_helper_families_keep_the_global_allowance() raises:
    needs_are(
        lowered_needs(
            String(
                "func @d(%a: i128, %b: i128) -> i128 {\n^entry:\n  ",
                "%q: i128 = sdiv %a, %b @0\n  ret %q @0\n}\n\n",
                "func @n(%a: i64, %b: i64) -> i64 {\n^entry:\n  ",
                "%q: i64 = urem %a, %b @0\n  ret %q @0\n}\n\n",
                "func @c(%a: i128, %b: i128) -> i128 {\n^entry:\n  ",
                "%q: i128 = call @d %a, %b @0\n  %r: i128 = urem %q, %b @0\n  ",
                "ret %r @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
            )
        ),
        [need(88, False), need(48, False), need(168, False)],
    )
    var floats: List[Tuple[String, String]] = [
        (String("f32"), String("fma round(rne) %a, %b, %c")),
        (String("f64"), String("fma round(rne) %a, %b, %c")),
        (String("f32"), String("frem %a, %b")),
        (String("f64"), String("fmod %a, %b")),
    ]
    for c in floats:
        var ty = c[0]
        var text = String(
            "func @f(%a: ",
            ty,
            ", %b: ",
            ty,
            ", %c: ",
            ty,
            ") -> ",
            ty,
            " {\n^entry:\n  ",
            "%r: ",
            ty,
            " = ",
            c[1],
            " @0\n  ret %r @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
        )
        needs_are(lowered_needs(text), [need(72, False)])
    for op in [
        "memcpy nonatomic %d, %d, %n",
        "memmove nonatomic %d, %d, %n",
        "memset nonatomic %d, %v, %n",
    ]:
        var text = String(
            "func @f(%d: ptr, %v: i8, %n: i64) {\n^entry:\n  ",
            op,
            " @0\n  ret @0\n}\n\n",
            "locs {\n  @0 = unknown\n}\n",
        )
        needs_are(lowered_needs(text), [need(72, False)])


def test_lowering_resolves_forward_calls_and_the_first_duplicate_symbol() raises:
    var text = String(
        "func @main() {\n^entry:\n  call @leaf @0\n  ret @0\n}\n\n",
        "func @leaf() {\n^entry:\n  ret @0\n}\n\n",
        "func @leaf(%x: i128) {\n^entry:\n  ret @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )
    assert_equal(lowered_needs(text)[0], need(32, False))
    text = String(
        "func @leaf() {\n^entry:\n  ret @0\n}\n\n",
        "func @main() {\n^entry:\n  call @leaf @0\n  ret @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )
    assert_equal(lowered_needs(text)[1], need(32, False))


def test_emitted_mixed_calls_keep_their_stack_reservation() raises:
    var params = List[String]()
    var args = List[String]()
    for i in range(6):
        params.append(String("%a", i, ": i64"))
        args.append(String("%a", i))
    for i in range(9):
        params.append(String("%x", i, ": f64"))
        args.append(String("%x", i))
    params.append("%p: i128")
    args.append("%p")
    var text = String(
        "func @g(",
        joined(params),
        ") -> i128, i64 {\n^entry:\n  ret %p, %a0 @0\n}\n\n",
        "func @f(",
        joined(params),
        ") {\n^entry:\n  ",
        "%r: i128, %s: i64 = call @g ",
        joined(args),
        " @0\n  ",
        "%t: f64 = fma round(rne) %x0, %x1, %x2 @0\n  ret @0\n}\n\n",
        "locs {\n  @0 = unknown\n}\n",
    )
    var m = parse_ok(text)
    var got: List[Need]
    try:
        got = lower.module(m).needs.copy()
    except ds:
        raise Error(String("lowering failed:\n", shown(ds)))
    needs_are(got, [need(160, False), need(416, False)])


def test_only_eligible_callback_frames_raise_the_standalone_minimum() raises:
    for variant in range(3):
        var marker = "nocallback " if variant == 1 else ""
        var linkage = "export " if variant < 2 else ""
        var text = String(
            "extern ",
            marker,
            "@getpid() -> i32 {\n}\nfunc ",
            linkage,
            "@heavy() {\n^e:\n  %scratch: ptr = alloca stack i8 2097152 @0\n",
            "  ret @0\n}\nfunc @via() -> i32 {\n^e:\n",
            "  %r: i32 = call @getpid @0\n  ret %r @0\n}\n",
            "func @top() -> i32 {\n^e:\n  %r: i32 = call @via @0\n",
            "  ret %r @0\n}\nlocs {\n  @0 = unknown\n}\n",
        )
        var ns = lowered_needs(text)
        assert_true(ns[0].bytes >= 2097152)
        assert_true(not ns[0].unbounded)
        for i in range(1, 3):
            assert_true(ns[i].unbounded, text)
            assert_equal(ns[i].bytes >= 2097152, variant == 0, text)


def test_an_indirect_call_keeps_a_declaration_s_callback_promise() raises:
    for variant in range(2):
        var marker = "nocallback " if variant == 1 else ""
        var text = String(
            "extern ",
            marker,
            "@getpid() -> i32 {\n}\nfunc export ",
            "@heavy() {\n^e:\n  %scratch: ptr = alloca stack i8 2097152 @0\n",
            "  ret @0\n}\nfunc @via() -> i32 {\n^e:\n",
            "  %p: ptr = funcaddr @getpid @0\n",
            "  %r: i32 = call_indirect params() results(i32) %p @0\n",
            "  ret %r @0\n}\nlocs {\n  @0 = unknown\n}\n",
        )
        var ns = lowered_needs(text)
        assert_true(ns[1].unbounded, text)
        assert_equal(ns[1].bytes >= 2097152, variant == 0, text)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
