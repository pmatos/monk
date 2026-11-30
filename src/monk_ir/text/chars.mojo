"""Characters, strings and symbols (`lean/Koan/Text/Lexical.lean`): the port
of funk's `text/chars.rs`.

A string escapes the control characters (Unicode's Cc), the format
characters (Cf) of Unicode 16.0 and U+2028 and U+2029. Outside strings, a
text holds none of them except the tab and the line feed, not even in a
comment.
"""

from monk_ir.ir.names import is_word


def is_escaped(n: UInt32) -> Bool:
    """A code point that a string escapes (`isEscaped`)."""
    if n < 0x20 or (n >= 0x7F and n <= 0x9F) or n == 0x2028 or n == 0x2029:
        return True
    return is_format_char(n)


def is_format_char(n: UInt32) -> Bool:
    """A format character (category Cf) of Unicode 16.0 (`formatChars`)."""
    return (
        n == 0xAD
        or (n >= 0x600 and n <= 0x605)
        or n == 0x61C
        or n == 0x6DD
        or n == 0x70F
        or (n >= 0x890 and n <= 0x891)
        or n == 0x8E2
        or n == 0x180E
        or (n >= 0x200B and n <= 0x200F)
        or (n >= 0x202A and n <= 0x202E)
        or (n >= 0x2060 and n <= 0x2064)
        or (n >= 0x2066 and n <= 0x206F)
        or n == 0xFEFF
        or (n >= 0xFFF9 and n <= 0xFFFB)
        or n == 0x110BD
        or n == 0x110CD
        or (n >= 0x13430 and n <= 0x1343F)
        or (n >= 0x1BCA0 and n <= 0x1BCA3)
        or (n >= 0x1D173 and n <= 0x1D17A)
        or n == 0xE0001
        or (n >= 0xE0020 and n <= 0xE007F)
    )


def allowed_outside_strings(n: UInt32) -> Bool:
    """A code point that a text may hold outside strings, comments included
    (`allowedOutsideStrings`)."""
    return n == 9 or n == 10 or not is_escaped(n)


def hex_lower(var n: UInt32) -> String:
    """`n` in lowercase hexadecimal digits, with no prefix."""
    if n == 0:
        return "0"
    var digits = List[Byte]()
    while n > 0:
        var d = Byte(n & 15)
        digits.append(d + 48 if d < 10 else d + 87)
        n >>= 4
    digits.reverse()
    return String(from_utf8_lossy=digits)


def quote(s: StringSpan) -> String:
    """The canonical spelling of a string, with its quotes (`quote`)."""
    var out = String('"')
    for cp in s.codepoints():
        var n = cp.to_u32()
        if n == 34:
            out += '\\"'
        elif n == 92:
            out += "\\\\"
        elif n == 10:
            out += "\\n"
        elif n == 9:
            out += "\\t"
        elif is_escaped(n):
            out += String("\\u{", hex_lower(n), "}")
        else:
            out += String(cp)
    out += '"'
    return out^


def print_symbol(s: StringSpan) -> String:
    """The canonical spelling of a symbol: `@` and its name, quoted unless
    the name is a word (`printSymbol`)."""
    if is_word(s):
        return String("@", s)
    return String("@", quote(s))
