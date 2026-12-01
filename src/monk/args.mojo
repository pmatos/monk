"""The arguments of monk as its command line gives them: bytes, which must
be UTF-8, and the text that names an argument that is not, as funk's
message gives it with Rust's `Debug` of an `OsStr`.
"""

from std.sys import argv

from monk_ir.text.chars import hex_lower
from monk_ir.text.parse import utf8_valid_up_to

from monk_ir.text.debug_escapes import debug_escaped_ranges, is_debug_escaped


def raw_args() -> List[List[Byte]]:
    """The bytes of each argument after the program's name."""
    var out = List[List[Byte]]()
    var a = argv()
    for i in range(1, len(a)):
        out.append(List[Byte](a[i].as_bytes()))
    return out^


def utf8_width(lead: Byte) -> Int:
    """The length of the UTF-8 sequence that `lead` starts."""
    if lead < 0x80:
        return 1
    if lead < 0xE0:
        return 2
    if lead < 0xF0:
        return 3
    return 4


def os_debug(bytes: Span[Byte, _]) -> String:
    """`bytes` as Rust's `Debug` writes an `OsStr` on Unix: quoted, each
    character escaped as a `str`'s `Debug` escapes it, and each byte that
    is not part of a UTF-8 character as `\\xHH`."""
    var ranges = debug_escaped_ranges()
    var out = String('"')
    var i = 0
    while i < len(bytes):
        var w = utf8_width(bytes[i])
        if i + w > len(bytes) or utf8_valid_up_to(bytes[i : i + w]) != w:
            var h = hex_lower(UInt32(bytes[i])).upper()
            out += "\\x"
            if h.byte_length() < 2:
                out += "0"
            out += h
            i += 1
            continue
        var c = UInt32(bytes[i])
        if w > 1:
            c = c & (UInt32(0x7F) >> UInt32(w))
            for k in range(1, w):
                c = (c << 6) | UInt32(bytes[i + k] & 0x3F)
        if c == 0:
            out += "\\0"
        elif c == 9:
            out += "\\t"
        elif c == 10:
            out += "\\n"
        elif c == 13:
            out += "\\r"
        elif c == 34:
            out += '\\"'
        elif c == 92:
            out += "\\\\"
        elif is_debug_escaped(c, ranges):
            out.write("\\u{", hex_lower(c), "}")
        else:
            out += String(from_utf8_lossy=bytes[i : i + w])
        i += w
    out += '"'
    return out^
