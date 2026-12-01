"""Helpers shared by the ports of funk's x86-64 integration tests
`tests/arith.rs`, `tests/bitwise.rs`, `tests/compare.rs`, `tests/width.rs`,
`tests/div.rs` and `tests/div128.rs`: the assembly of a small module, and
the extension that `width::extend` writes."""

from std.testing import assert_true

from common import parse_ok
from x86_64_common import compiled


def assembly(text: String) raises -> String:
    """The assembly of the module of the core text `text`, or fails the
    test with its parse error or its diagnostics."""
    return compiled(parse_ok(text)).module


def one_op(params: String, result: String, line: String) raises -> String:
    """The assembly of `@f(params) -> result` with the one op `line`, whose
    result is `%r`."""
    return assembly(
        String(
            "func @f(",
            params,
            ") -> ",
            result,
            " {\n^entry:\n  ",
            line,
            " @0\n  ret %r @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
        )
    )


def lowered(w: UInt32, line: String) raises -> String:
    """The assembly of `@f(%a: iW, %b: iW) -> iW` with the one op `line`,
    whose result is `%r`."""
    var ty = String("i", w)
    return one_op(String("%a: ", ty, ", %b: ", ty), ty, line)


def contains(asm: String, code: String) raises:
    """Asserts that `code` is in `asm`."""
    assert_true(code in asm, String(code, "\nnot in\n", asm))


def extend(zero: Bool, w: UInt32, rcx: Bool) -> String:
    """The instructions that zero-extend (`zero`) or sign-extend `%rax` or
    `%rcx` from `w` bits, as `width::extend` writes them."""
    var q = "%rcx" if rcx else "%rax"
    var l = "%ecx" if rcx else "%eax"
    var b = "%cl" if rcx else "%al"
    var h = "%cx" if rcx else "%ax"
    match (zero, w):
        case (_, 64):
            return String()
        case (True, 1):
            return String("\tandl\t$1, ", l, "\n")
        case (True, 8):
            return String("\tmovzbl\t", b, ", ", l, "\n")
        case (True, 16):
            return String("\tmovzwl\t", h, ", ", l, "\n")
        case (True, _):
            return String("\tmovl\t", l, ", ", l, "\n")
        case (False, 1):
            return String("\tshlq\t$63, ", q, "\n\tsarq\t$63, ", q, "\n")
        case (False, 8):
            return String("\tmovsbq\t", b, ", ", q, "\n")
        case (False, 16):
            return String("\tmovswq\t", h, ", ", q, "\n")
        case _:
            return String("\tmovslq\t", l, ", ", q, "\n")
