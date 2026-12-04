"""The port of funk's crates/funk-x86-64/tests/call.rs.

How `call` is lowered (pmatos/funk#20): System V between monk functions
(ADR-2026-10-30-1232), the arguments past the sixth pushed with padding
to keep `%rsp` 16-byte aligned, no extension of any argument or result
(`docs/decisions/x86-64-backend-abi.md#calls-between-funk-functions`),
the callee's symbol as ADR-2026-10-30-1232 spells it, no callee-saved
register but `%rbp` ever written, and no call that lands more than a
page below the stack's last access.
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from x86_64_common import shown
from x86_64_it_b_common import module_asm, program_of, uncompiled


def module(funcs: String) -> String:
    """The text of the module of the functions `funcs`, each with its ops
    at `@0`."""
    return String(
        funcs, '\nlocs {\n  @0 = unknown\n  @1 = "c.c":1:1 to 1:2\n}\n'
    )


def lowered(funcs: String) raises -> String:
    """The assembly of the functions `funcs`."""
    return module_asm(module(funcs))


def assert_has(asm: String, lines: List[String]) raises:
    """Asserts that `asm` holds the instructions `lines`, each on a line of
    its own, in a row."""
    var want = String()
    for l in lines:
        want += String("\t", l, "\n")
    assert_true(want in asm, String(want, "\nnot in\n", asm))


def fields(line: String) -> List[String]:
    """The parts of `line`, trimmed, between its tabs."""
    var parts = List[String]()
    for p in line.strip().split("\t"):
        parts.append(String(p))
    return parts^


def number(text: String) -> Optional[Int]:
    """The decimal integer that the whole of `text` writes, with an optional
    sign, as Rust's `str::parse::<i64>` reads it."""
    var digits = text
    var negative = False
    if text.startswith("-") or text.startswith("+"):
        negative = text.startswith("-")
        digits = String(text[byte=1:])
    if digits.byte_length() == 0:
        return None
    var value = 0
    for b in digits.as_bytes():
        if b < UInt8(ord("0")) or b > UInt8(ord("9")):
            return None
        value = value * 10 + Int(b - UInt8(ord("0")))
    return -value if negative else value


def immediate(ops: String, suffix: String) raises -> Optional[Int]:
    """The immediate of the operands `ops`, `$N` followed by `suffix`, or
    None when `ops` does not end with `suffix`."""
    if not ops.endswith(suffix):
        return None
    var n = number(
        String(ops[byte = 1 : ops.byte_length() - suffix.byte_length()])
    )
    assert_true(Bool(n), ops)
    return n


def is_entry_label(parts: List[String]) -> Bool:
    """Whether `parts` is a function's label: one part that ends with `:`,
    neither a local label nor `1:`."""
    if len(parts) != 1:
        return False
    ref label = parts[0]
    return label.endswith(":") and not label.startswith(".") and label != "1:"


def chain(n: Int, types: List[String]) -> String:
    """`@callee` with `n` parameters of the types `types` in turn, which
    returns its first, and `@caller`, which passes its own parameters in
    reverse order to it."""
    return returning(n, 1, types)


def returning(n: Int, r: Int, types: List[String]) -> String:
    """`chain`, where `@callee` returns its first parameter `r` times and
    `@caller` returns all `r` results of its call: in memory when `r` is
    more than two (ADR-2026-10-30-1232)."""
    var forward = List[String]()
    var reverse = List[String]()
    for k in range(n):
        forward.append(String("%p", k, ": ", types[k % len(types)]))
        reverse.append(String("%p", k, ": ", types[(n - 1 - k) % len(types)]))
    var args = List[String]()
    for k in range(n - 1, -1, -1):
        args.append(String("%p", k))
    var names = List[String]()
    var defs = List[String]()
    var rtypes = List[String]()
    var firsts = List[String]()
    for k in range(r):
        var name = String("%r") if k == 0 else String("%r", k)
        defs.append(String(name, ": ", types[0]))
        names.append(name^)
        rtypes.append(types[0])
        firsts.append("%p0")
    var result_types = String(", ").join(rtypes)
    return String(
        "func @callee(",
        String(", ").join(forward),
        ") -> ",
        result_types,
        " {\n^entry:\n  ret ",
        String(", ").join(firsts),
        " @0\n}\n\nfunc @caller(",
        String(", ").join(reverse),
        ") -> ",
        result_types,
        " {\n^entry:\n  ",
        String(", ").join(defs),
        " = call @callee ",
        String(", ").join(args),
        " @0\n  ret ",
        String(", ").join(names),
        " @0\n}\n",
    )


def test_six_arguments_go_in_registers_as_their_slots_hold_them() raises:
    var asm = lowered(chain(6, ["i8", "i1", "i16"]))
    assert_has(
        asm,
        [
            "# %r: i8 = call @callee %p5, %p4, %p3, %p2, %p1, %p0 @0",
            "movq\t-48(%rbp), %rdi",
            "movq\t-40(%rbp), %rsi",
            "movq\t-32(%rbp), %rdx",
            "movq\t-24(%rbp), %rcx",
            "movq\t-16(%rbp), %r8",
            "movq\t-8(%rbp), %r9",
            "call\tcallee",
            "movq\t%rax, -56(%rbp)",
            "# ret %r @0",
        ],
    )


def test_an_odd_number_of_stack_arguments_is_padded_to_keep_the_stack_aligned() raises:
    # `%p0` is the seventh argument: at `(%rsp)` at the call.
    var asm = lowered(chain(7, ["i32", "i64"]))
    assert_has(
        asm,
        [
            "subq\t$8, %rsp",
            "pushq\t-8(%rbp)",
            "movq\t-56(%rbp), %rdi",
            "movq\t-48(%rbp), %rsi",
            "movq\t-40(%rbp), %rdx",
            "movq\t-32(%rbp), %rcx",
            "movq\t-24(%rbp), %r8",
            "movq\t-16(%rbp), %r9",
            "call\tcallee",
            "addq\t$16, %rsp",
            "movq\t%rax, -64(%rbp)",
        ],
    )


def test_an_even_number_of_stack_arguments_needs_no_padding() raises:
    var asm = lowered(chain(8, ["i1", "i8", "i16", "i32", "i64"]))
    assert_has(
        asm,
        [
            "# %r: i1 = call @callee %p7, %p6, %p5, %p4, %p3, %p2, %p1, %p0 @0",
            "pushq\t-8(%rbp)",
            "pushq\t-16(%rbp)",
            "movq\t-64(%rbp), %rdi",
        ],
    )
    assert_has(asm, ["call\tcallee", "addq\t$16, %rsp"])
    assert_false("subq\t$8, %rsp" in asm, asm)


def test_no_argument_and_no_result_is_extended() raises:
    # A narrow argument and result are moved whole: the only extension in
    # the callee is the `i1` result's (ADR-2026-10-30-1232).
    var asm = lowered(chain(9, ["i1", "i8", "i16"]))
    for ext in ["movs", "movz", "andl", "shlq", "sarq", "cbtw", "cltq"]:
        for line in asm.split("\n"):
            if ext in line:
                assert_equal(
                    String(line), "\tandl\t$1, %eax", String(ext, " in\n", asm)
                )


def test_a_call_with_no_result_stores_nothing() raises:
    var asm = lowered(
        String(
            "func @sink(%x: i64) {\n^entry:\n  ret @0\n}\n\n",
            "func @f(%x: i64) -> i64 {\n^entry:\n  call @sink %x @0\n",
            "  call @f %x @1\n  ret %x @0\n}\n",
        )
    )
    assert_has(
        asm,
        [
            "# call @sink %x @0",
            "movq\t-8(%rbp), %rdi",
            "call\tsink",
            "# call @f %x @1",
            "movq\t-8(%rbp), %rdi",
            "call\tf",
            "# ret %x @0",
        ],
    )


def test_a_callee_is_named_by_its_symbol_in_the_object_file() raises:
    var asm = lowered(
        String(
            'func @"1"() {\n^entry:\n  ret @0\n}\n\n',
            'func @_end() {\n^entry:\n  call @"1" @0\n  call @_end @0\n',
            "  call @x @0\n  ret @0\n}\n\n",
            "func @x() {\n^entry:\n  ret @0\n}\n",
        )
    )
    assert_has(asm, ["call\t__funk_sym_31"])
    assert_has(asm, ["call\t__funk_sym_5f656e64"])
    assert_has(asm, ["call\tx"])


def check_registers_and_alignment(asm: String) raises:
    """Checks the assembly of every function: no callee-saved register but
    `%rbp` is named, `%rbp` is only saved, set, restored and used as the
    frame's base, and `%rsp` is 16-byte aligned at each `call`, counting
    from the alignment of a function's entry, 8 bytes past a multiple of
    16."""
    var below = 0
    for raw in asm.split("\n"):
        var line = String(raw)
        for reg in ["%rbx", "%ebx", "%bl", "%r12", "%r13", "%r14", "%r15"]:
            if reg in line:
                raise Error(String(line, "\n", asm))
        var rbp_ok = (
            line == "\tpushq\t%rbp"
            or line == "\tmovq\t%rsp, %rbp"
            or line.startswith("\t#")
            or "%rbp" not in line.replace("(%rbp)", "")
        )
        assert_true(rbp_ok, line)
        var parts = fields(line)
        if is_entry_label(parts):
            below = 8
        elif len(parts) != 2:
            continue
        elif parts[0] == "pushq":
            below += 8
        elif parts[0] == "subq":
            below += immediate(parts[1], ", %rsp").or_else(0)
        elif parts[0] == "addq":
            below -= immediate(parts[1], ", %rsp").or_else(0)
        elif parts[0] == "call" and below % 16 != 0:
            raise Error(String(below, " below at ", line, "\n", asm))


def test_a_call_keeps_the_stack_aligned_and_saves_no_register() raises:
    for n in range(14):
        check_registers_and_alignment(
            lowered(chain(max(n, 1), ["i8", "i64", "i1"]))
        )
        for r in [2, 3, 9]:
            var text = returning(max(n, 1), r, ["i16", "i1", "i32"])
            check_registers_and_alignment(lowered(text))
        var text = String("func @f() {\n^entry:\n")
        for k in range(n):
            text += String("  %v", k, ": i32 = const ", k, " @0\n")
        text += "  call @f @0\n  ret @0\n}\n"
        check_registers_and_alignment(lowered(text))


def touch(at: Int, mut deepest: Int, line: String, asm: String) raises:
    """Records an access `at` bytes below the function's entry, which must
    be at most a page below `deepest`, the deepest access so far."""
    if at - deepest > 4096:
        raise Error(String(at, " below ", deepest, ": ", line, "\n", asm))
    deepest = max(deepest, at)


def check_no_access_skips_a_page(asm: String) raises:
    """Checks that every access to the stack in every function is at most a
    page below the deepest one already made, counting in bytes below the
    function's entry, where the caller wrote the return address: the slots
    at `-N(%rbp)`, each push, the probe loop's pages and each call's return
    address (`docs/decisions/x86-64-backend.md#frames-and-slots`,
    `docs/decisions/x86-64-backend.md#stack-probes`)."""
    var below = 0
    var deepest = 0
    var pages = 1
    for raw in asm.split("\n"):
        var line = String(raw)
        # `leaq` of a slot, the address of a result area, touches nothing.
        var slot = line.find("(%rbp)")
        if slot and "leaq" not in line:
            var i = slot.value()
            var head = String(line[byte=:i])
            var start = 0
            if case .Some(tab) = head.rfind("\t"):
                start = max(start, tab + 1)
            if case .Some(space) = head.rfind(" "):
                start = max(start, space + 1)
            if case .Some(disp) = number(String(line[byte=start:i])):
                touch(8 - disp, deepest, line, asm)
        var parts = fields(line)
        if is_entry_label(parts):
            below = 0
            deepest = 0
        elif len(parts) != 2:
            continue
        elif parts[0] == "movl":
            if case .Some(count) = immediate(parts[1], ", %r11d"):
                pages = count
        elif parts[0] == "orq" and parts[1] == "$0, (%rsp)":
            touch(below, deepest, line, asm)
            for _ in range(1, pages):
                below += 4096
                touch(below, deepest, line, asm)
        elif parts[0] == "pushq":
            below += 8
            touch(below, deepest, line, asm)
        elif parts[0] == "subq":
            below += immediate(parts[1], ", %rsp").or_else(0)
        elif parts[0] == "addq":
            below -= immediate(parts[1], ", %rsp").or_else(0)
        elif parts[0] == "call":
            touch(below + 8, deepest, line, asm)


def consts(n: Int) -> String:
    """`n` ops, each defining an `i64` constant."""
    var out = String()
    for k in range(n):
        out += String("  %v", k, ": i64 = const ", k, " @0\n")
    return out^


def test_a_call_lands_at_most_a_page_below_the_last_access() raises:
    """A call lands at most a page below the last access, from frames of 0
    to 13 values and of about one and two pages, with no argument and with
    stack arguments, and with results in a result area at the frame's
    bottom: a frame of exactly a page is probed
    (`docs/decisions/x86-64-backend.md#stack-probes`)."""
    var seven = String(", ").join(List[String](length=7, fill="%x"))
    var callee = String(
        "func @g() {\n^entry:\n  ret @0\n}\n\n",
        (
            "func @h(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g:"
            " i64) {\n"
        ),
        "^entry:\n  ret @0\n}\n\n",
        (
            "func @h3(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g:"
            " i64) "
        ),
        "-> i64, i64, i64 {\n^entry:\n  ret %a, %b, %c @0\n}\n\n",
    )
    var ns = List[Int]()
    for n in range(14):
        ns.append(n)
    for n in range(500, 531):
        ns.append(n)
    for n in range(1015, 1031):
        ns.append(n)
    for n in ns:
        var text = String(
            callee,
            "func @f() {\n^entry:\n  call @g @0\n",
            consts(n),
            "  ret @0\n}\n\n",
            "func @f2(%x: i64) {\n^entry:\n  call @h ",
            seven,
            " @0\n",
            consts(n),
            "  ret @0\n}\n\n",
            "func @f3(%x: i64) {\n^entry:\n  ",
            "%a: i64, %b: i64, %c: i64 = call @h3 ",
            seven,
            " @0\n",
            consts(n),
            "  ret @0\n}\n",
        )
        var asm = lowered(text)
        check_no_access_skips_a_page(asm)
        if n == 512:
            assert_has(asm, ["movl\t$1, %r11d"])


def test_a_call_at_a_width_the_backend_does_not_lower_is_reported_once() raises:
    var ds = uncompiled(
        module(
            String(
                "func @g(%x: i7) -> i7 {\n^entry:\n  ret %x @0\n}\n\n",
                "func @f(%x: i7) -> i7 {\n^entry:\n  %y: i7 = call @g %x @1\n",
                "  ret %y @0\n}\n",
            )
        )
    )
    assert_equal(len(ds), 3, shown(ds))
    for d in ds:
        assert_false("call" in String(d), shown(ds))


def test_entry_restores_outgoing_space_and_reserves_its_peak() raises:
    """Entry generation uses the same outgoing convention as a koan call and
    restores its space before the runtime prints the result. Counts around
    a page make a missing or double-counted outgoing area visible in the
    reservation table, as well as exercising the register/stack
    transition."""
    var cases: List[Tuple[Int, Int, Int]] = [
        (0, 0, 20480),
        (6, 0, 20480),
        (7, 16, 20480),
        (8, 16, 20480),
        (509, 4032, 28672),
        (510, 4032, 28672),
        (511, 4048, 28672),
        (512, 4048, 28672),
        (513, 4064, 32768),
        (600, 4752, 32768),
    ]
    for c in cases:
        var n = c[0]
        var outgoing = c[1]
        var reservation = c[2]
        var params = List[String]()
        for k in range(n):
            params.append(String("%p", k, ": i64"))
        var text = String(
            "func @f(",
            String(", ").join(params),
            ") -> i64 {\n^entry:\n  %r: i64 = const 7 @0\n  ret %r @0\n}\n",
        )
        var program = program_of(module(text))
        assert_true("__funk_cli_target_0, f" in program.entry_bindings)
        var entry = program.entry.copy()
        var needle = "\tcall\t__funk_cli_target_0\n"
        var call = entry.find(needle)
        assert_true(Bool(call), entry)
        var after_call = String(
            entry[byte = call.value() + needle.byte_length() :]
        )
        var cleanup = String()
        if outgoing != 0:
            cleanup = String("\taddq\t$", outgoing, ", %rsp\n")
        # The result goes in the first slot, whose argument the call no
        # longer needs, and is printed from there (ADR-2026-10-30-1232).
        assert_true(
            after_call.startswith(
                String(
                    cleanup, "\tmovq\t%rax, -8(%rbp)\n\tmovq\t-8(%rbp), %rdi\n"
                )
            ),
            String(n, " arguments: ", after_call),
        )
        var row = String(
            "\t.quad\t.Lname0, 2, ",
            n,
            ", __funk_entry_0, ",
            reservation,
            ", 0\n",
        )
        assert_true(row in entry, String(n, " arguments: ", entry))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
