"""Which strings are names and words (`isName` and `isWord` in
`lean/Koan/Syntax/Module.lean`): the port of funk's `ir/names.rs`.

A value name or a block label is one or more name characters: ASCII
letters, digits, `_` and `.`. A word is a name that starts with a letter or
`_`. A symbol may be any string; the text quotes it when it is not a word.
"""


def is_word_start(c: Byte) -> Bool:
    """An ASCII letter or `_`: a byte that may start a word."""
    return (c >= 65 and c <= 90) or (c >= 97 and c <= 122) or c == 95


def is_digit(c: Byte) -> Bool:
    """An ASCII digit."""
    return c >= 48 and c <= 57


def is_name_char(c: Byte) -> Bool:
    """A name character: an ASCII letter, a digit, `_` or `.`."""
    return is_word_start(c) or is_digit(c) or c == 46


def is_name(s: StringSpan) -> Bool:
    """One or more name characters: a valid value name or block label."""
    var b = s.as_bytes()
    if len(b) == 0:
        return False
    for c in b:
        if not is_name_char(c):
            return False
    return True


def is_word(s: StringSpan) -> Bool:
    """A name that starts with a letter or `_`."""
    var b = s.as_bytes()
    return len(b) > 0 and is_word_start(b[0]) and is_name(s)


def is_dialect_word(s: StringSpan) -> Bool:
    """A word of a dialect other than the core: a word that holds a `.`,
    such as `toy.cell` (`isDialectWord`). Every kind of item that a dialect
    registers is one."""
    return is_word(s) and "." in s


def word_dialect(w: StringSpan) -> Optional[String]:
    """The dialect that the word `w` names: the part before its first `.`,
    or `None` for a bare word, which is the core's (ADR-2026-11-09-1543).
    `toy.a.b` names `toy`."""
    var at = w.find(".")
    if not at:
        return None
    return String(w[byte = : at.value()])


def whole(s: StringSpan) -> Bool:
    """A whole number with no leading zeros."""
    if s == "0":
        return True
    var b = s.as_bytes()
    if len(b) == 0 or b[0] == 48:
        return False
    for c in b:
        if not is_digit(c):
            return False
    return True


def is_float_lit(s: StringSpan) -> Bool:
    """Whether `s` is a float literal as the lexer reads it back
    (`FloatLit.valid` in `lean/Koan/Syntax/Module.lean`): `-`, if any, a
    whole number with no leading zeros, `.`, one or more digits, and `e` and
    an integer with no leading zeros that is not `-0`, if any; or `0x` and
    one or more lowercase hexadecimal digits."""
    if s.startswith("0x"):
        var hex = s.as_bytes()[2:]
        if len(hex) == 0:
            return False
        for c in hex:
            if not (is_digit(c) or (c >= 97 and c <= 102)):
                return False
        return True
    var body = s[byte=1:] if s.startswith("-") else s[byte=0:]
    var mantissa = body
    var has_exp = False
    var exp = body[byte=0:0]
    var e = body.find("e")
    if e:
        mantissa = body[byte = : e.value()]
        exp = body[byte = e.value() + 1 :]
        has_exp = True
    var found = mantissa.find(".")
    if not found:
        return False
    var dot = found.value()
    var int_part = mantissa[byte=:dot]
    var frac = mantissa[byte = dot + 1 :]
    var exp_ok = True
    if has_exp:
        if exp.startswith("-"):
            var mag = exp[byte=1:]
            exp_ok = mag != "0" and whole(mag)
        else:
            exp_ok = whole(exp)
    if not whole(int_part) or frac.byte_length() == 0:
        return False
    for c in frac.as_bytes():
        if not is_digit(c):
            return False
    return exp_ok
