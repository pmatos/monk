"""Tests through the outgoing call interface: placement and its
accounting. The tests of funk's `abi/call_tests.rs`."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_x86_64.abi.abi import Arg, call, outgoing_bytes
from monk_x86_64.abi.layout import layout
from monk_x86_64.asm import Asm, Mem
from monk_x86_64.width import Class


def check_call(words: List[Int]) raises:
    """`check_classes` on integer arguments of `words` eightbytes each."""
    var classes = List[Class]()
    for w in words:
        classes.append(Class.int(w))
    check_classes(classes)


def check_classes(classes: List[Class]) raises:
    """Walks the emitted call on distinct source slots, for arguments of the
    classes `classes`. It checks the eightbyte passed at each place of the
    layout, register or stack, that the rest of the stack area is padding,
    stack alignment at the call, the peak outgoing space reported to stack
    reservation, and restoration after the call."""
    var used = 0
    var args = List[Arg]()
    for c in classes:
        used += c.words()
        args.append(Arg(Mem(Int32(-8 * used)), c))
    var asm = Asm()
    var bytes = call(asm, "1", args)
    var text = asm^.finish()
    var below: UInt64 = 0
    var peak: UInt64 = 0
    # The eightbytes put below the caller's `%rsp`, from the top down:
    # `None` for padding.
    var pushed = List[Optional[String]]()
    var registers = List[Tuple[String, String]]()
    var at_call: Optional[List[Optional[String]]] = None
    for raw in text.split("\n"):
        var line = String(raw).strip()
        if line.byte_length() == 0:
            continue
        var tab = line.find("\t")
        if not tab:
            raise Error(String("no operands: ", line))
        var op = String(line[byte = : tab.value()])
        var operands = String(line[byte = tab.value() + 1 :])
        if op == "subq" or op == "addq":
            assert_true(operands.endswith(", %rsp"), text)
            var amount = UInt64(
                atol(operands[byte = 1 : operands.byte_length() - 6])
            )
            if op == "subq":
                assert_false(Bool(at_call), text)
                assert_equal(amount % 8, 0, text)
                below += amount
                for _ in range(amount // 8):
                    pushed.append(None)
            else:
                assert_true(Bool(at_call), text)
                below -= amount
        elif op == "pushq":
            assert_false(Bool(at_call), text)
            below += 8
            pushed.append(operands)
        elif op == "movq":
            assert_false(
                Bool(at_call), String("cleanup must preserve %rax: ", text)
            )
            var comma = operands.find(", ")
            var source = String(operands[byte = : comma.value()])
            var register = String(operands[byte = comma.value() + 2 :])
            registers.append((register, source))
        elif op == "call":
            assert_false(Bool(at_call), text)
            assert_equal(operands, "__funk_sym_31")
            assert_equal(below % 16, 0, text)
            assert_equal(below, bytes, text)
            at_call = pushed.copy()
        else:
            raise Error(String("unexpected op, such as an extension: ", line))
        peak = max(peak, below)
    assert_true(Bool(at_call), "the call is made")
    assert_equal(below, 0, String("outgoing space survives the call: ", text))
    assert_equal(peak, bytes)
    var l = layout(classes)
    assert_equal(bytes, UInt64(l.stack))
    # The eightbyte `at` bytes above `%rsp` at the call is the one pushed
    # `at / 8` places before the last.
    var stack = List[Optional[String]]()
    ref at = at_call.value()
    for i in range(len(at) - 1, -1, -1):
        stack.append(at[i])
    var expected = List[Tuple[String, String]]()
    for i in range(len(args)):
        ref locs = l.args[i]
        assert_equal(len(locs), args[i].class_.words())
        var slots = [args[i].slot, args[i].slot.high()]
        for k in range(len(locs)):
            var slot = slots[k]
            match locs[k]:
                case .reg(r):
                    expected.append((r.q(), String(slot)))
                case .xmm(n):
                    expected.append((String("%xmm", n), String(slot)))
                case .stack(s):
                    var got = stack[s // 8]
                    stack[s // 8] = None
                    assert_true(
                        Bool(got) and got.value() == String(slot),
                        String("at ", s, ": ", text),
                    )
    for s in stack:
        assert_false(Bool(s), text)
    assert_equal(len(registers), len(expected), text)
    for i in range(len(registers)):
        assert_equal(registers[i][0], expected[i][0], text)
        assert_equal(registers[i][1], expected[i][1], text)
    var all_int = True
    for c in classes:
        if c != Class.Int:
            all_int = False
    if all_int:
        var n = len(classes)
        var want: UInt64 = 0
        if n > 6:
            want = UInt64((n - 6 + 1) // 2) * 16
        assert_equal(bytes, want)


def test_calls_place_arguments_and_report_exactly_the_space_they_restore() raises:
    var ns = List[Int]()
    for n in range(14):
        ns.append(n)
    for n in [511, 512, 513, 600]:
        ns.append(n)
    for n in ns:
        check_call(List[Int](length=n, fill=1))


def test_calls_of_i128_arguments_place_both_halves_where_the_layout_says() raises:
    """Arguments of one and two eightbytes, mixed: every pattern of up to 10
    arguments, and longer ones drawn from a fixed sequence."""
    for n in range(11):
        for bits in range(1 << n):
            var words = List[Int]()
            for k in range(n):
                words.append(1 + ((bits >> k) & 1))
            check_call(words)
    var seed: UInt64 = 0x9E37_79B9_7F4A_7C15
    for _ in range(200):
        seed ^= seed << 13
        seed ^= seed >> 7
        seed ^= seed << 17
        var n = 11 + Int(seed % 40)
        var words = List[Int]()
        for k in range(n):
            words.append(1 + Int((seed >> UInt64(k % 64)) & 1))
        check_call(words)


def test_calls_of_float_arguments_place_them_where_the_layout_says() raises:
    """Integers, `i128`s and floats, mixed: every pattern of up to 7
    arguments, and runs of floats past the eight SSE registers."""
    var all = [Class.Int, Class.Pair, Class.Sse]
    for n in range(8):
        var count = 1
        for _ in range(n):
            count *= 3
        for code in range(count):
            var classes = List[Class]()
            var p = 1
            for _ in range(n):
                classes.append(all[code // p % 3])
                p *= 3
            check_classes(classes)
    for n in [8, 9, 10, 17]:
        check_classes(List[Class](length=n, fill=Class.Sse))
        var mixed = List[Class](length=7, fill=Class.Int)
        mixed.extend(List[Class](length=n, fill=Class.Sse))
        mixed.append(Class.Pair)
        check_classes(mixed)


def test_variadic_calls_count_the_vector_registers_after_placing_every_argument() raises:
    for count in [0, 1, 7, 8, 9]:
        var args: List[Arg] = [Arg(Mem(-8), Class.Int)]
        for i in range(count):
            args.append(Arg(Mem(Int32(-16 - i * 8)), Class.Sse))
        args.append(Arg(Mem(-96), Class.Pair))
        var asm = Asm()
        _ = call(asm, "variadic", args, True)
        var code = asm^.finish()
        assert_true(
            String("movl\t$", min(count, 8), ", %eax\n\tcall\tvariadic")
            in code,
            code,
        )


def test_outgoing_space_fits_the_cleanup_immediate_without_overflow() raises:
    """Extreme sizes cannot be exercised with actual argument slots without
    allocating GiB. Check the emitter's arithmetic at the encoding limit."""
    var most = UInt(Int32.max) & ~UInt(15)
    assert_equal(outgoing_bytes(most).value(), Int32.max & ~15)
    assert_false(Bool(outgoing_bytes(most + 16)))
    assert_false(Bool(outgoing_bytes(UInt.max)))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
