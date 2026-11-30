"""The one canonical text format of koan (P3, ADR-2026-10-29-2014;
`lean/Koan/Text/`): the entry points of funk's `text/mod.rs`.

`parse` reads a text in two steps: it reads the tokens by the one grammar
that covers every dialect, then decodes what the grammar leaves generic
through the `Registry`. `print_module` writes the one canonical spelling.
`parse(print(m)) == m` for every well-formed module, and `print(parse(t)) ==
t` for every text printed from one (ADR-2026-10-29-2014).
"""

from monk_ir.ir.module import Module
from monk_ir.registry.registry import Registry
from monk_ir.text.decode import decode_module
from monk_ir.text.errors import ParseError, TextPos
from monk_ir.text.grammar import parse_syntax


def parse(var text: String, reg: Registry) raises ParseError -> Module:
    """Parses a text into a module, decoding its ops and types through
    `reg`. A text with several errors is rejected at the first error of the
    earliest phase: characters and tokens, then the grammar, then decoding,
    which checks each function's definitions before its ops."""
    var syntax = parse_syntax(text^)
    return decode_module(syntax^, reg)


def utf8_valid_up_to(bytes: Span[Byte, _]) -> Int:
    """The length of the longest prefix of `bytes` that is UTF-8, as Rust's
    `Utf8Error::valid_up_to` gives it: no overlong form, no surrogate and
    nothing above U+10FFFF."""
    var i = 0
    var n = len(bytes)
    while i < n:
        var b0 = Int(bytes[i])
        if b0 < 0x80:
            i += 1
            continue
        var need: Int
        var lo = 0x80
        var hi = 0xBF
        if b0 >= 0xC2 and b0 <= 0xDF:
            need = 1
        elif b0 >= 0xE0 and b0 <= 0xEF:
            need = 2
            if b0 == 0xE0:
                lo = 0xA0
            elif b0 == 0xED:
                hi = 0x9F
        elif b0 >= 0xF0 and b0 <= 0xF4:
            need = 3
            if b0 == 0xF0:
                lo = 0x90
            elif b0 == 0xF4:
                hi = 0x8F
        else:
            return i
        if i + need >= n:
            return i
        var b1 = Int(bytes[i + 1])
        if b1 < lo or b1 > hi:
            return i
        for k in range(2, need + 1):
            var b = Int(bytes[i + k])
            if b < 0x80 or b > 0xBF:
                return i
        i += need + 1
    return n


def parse_bytes(
    bytes: Span[Byte, _], reg: Registry
) raises ParseError -> Module:
    """Parses the bytes of a file. Bytes that are not UTF-8 are a parse
    error at the first byte that is not."""
    var valid = utf8_valid_up_to(bytes)
    if valid < len(bytes):
        var line = 1
        var line_start = 0
        for i in range(valid):
            if bytes[i] == 10:
                line += 1
                line_start = i + 1
        raise ParseError(
            TextPos(line, valid - line_start + 1), "the text is not UTF-8"
        )
    return parse(String(from_utf8_lossy=bytes), reg)
