"""The tokens of koan text (`lean/Koan/Text/Lexical.lean`, "Tokens"): the
port of funk's `text/lexer.rs`.

Whitespace and comments may come before, between and after tokens. Tokens
are read by maximal munch, and a value, a label, a symbol written as a word,
a location reference, a word, an integer or a float literal must not run
into a name character: `@1x` and `1.5x` are errors, while `const-1` reads
as `const -1`. A whole number followed by `.` and a digit, or `0` followed
by `x`, starts a float literal, kept as it is written (ADR-2026-11-11-1438).
"""

from monk_ir.ir.names import is_name_char, is_word, is_word_start
from monk_ir.text.chars import (
    allowed_outside_strings,
    hex_lower,
    is_escaped,
    print_symbol,
    quote,
)
from monk_ir.text.errors import ParseError, TextPos

comptime VALUE = 0
comptime LABEL = 1
comptime SYM = 2
comptime LOCREF = 3
comptime WORD = 4
comptime INT = 5
comptime STR = 6
comptime FLOAT = 7
comptime LPAREN = 8
comptime RPAREN = 9
comptime LBRACE = 10
comptime RBRACE = 11
comptime COMMA = 12
comptime COLON = 13
comptime EQ = 14
comptime ARROW = 15
comptime ELLIPSIS = 16
"""`...`, which ends a variadic parameter list."""
comptime EOF = 17


@fieldwise_init
struct Tok(Copyable, Equatable, Movable):
    """A token: its kind, and the name, symbol, integer's spelling, string
    or float literal that it holds."""

    var kind: Int
    """One of VALUE to EOF."""
    var text: String
    """The value's or label's name, the symbol, the word, the integer's
    canonical spelling, the string or the float literal as written."""
    var loc: UInt32
    """The number of a location reference."""

    @staticmethod
    def of(kind: Int) -> Tok:
        """A token that holds nothing."""
        return Tok(kind, String(), 0)

    @staticmethod
    def with_text(kind: Int, var text: String) -> Tok:
        """A token that holds `text`."""
        return Tok(kind, text^, 0)

    def describe(self) -> String:
        """How a message names the token."""
        if self.kind == VALUE:
            return String("value %", self.text)
        if self.kind == LABEL:
            return String("label ^", self.text)
        if self.kind == SYM:
            return String("symbol ", print_symbol(self.text))
        if self.kind == LOCREF:
            return String("location reference @", self.loc)
        if self.kind == WORD:
            return String("word ", self.text)
        if self.kind == INT:
            return String("integer ", self.text)
        if self.kind == FLOAT:
            return String("float literal ", self.text)
        if self.kind == STR:
            return String("string ", quote(self.text))
        if self.kind == LPAREN:
            return "("
        if self.kind == RPAREN:
            return ")"
        if self.kind == LBRACE:
            return "{"
        if self.kind == RBRACE:
            return "}"
        if self.kind == COMMA:
            return ","
        if self.kind == COLON:
            return ":"
        if self.kind == EQ:
            return "="
        if self.kind == ARROW:
            return "->"
        if self.kind == ELLIPSIS:
            return "..."
        return "the end of the text"


@fieldwise_init
struct Token(Copyable, Movable):
    """A token and where it starts."""

    var tok: Tok
    var pos: TextPos


def code_point(c: UInt32) -> String:
    """How a message names a character: `U+000D`."""
    var h = hex_lower(c).upper()
    var out = String("U+")
    for _ in range(4 - h.byte_length()):
        out += "0"
    out += h
    return out^


def char_debug(c: UInt32) -> String:
    """A character as Rust's `{:?}` writes it, for the characters that a
    message names this way: a name character, a line feed or a tab."""
    if c == 10:
        return "'\\n'"
    if c == 9:
        return "'\\t'"
    return String("'", chr(Int(c)), "'")


def is_hex_digit(c: UInt32) -> Bool:
    """A lowercase hexadecimal digit."""
    return (c >= 48 and c <= 57) or (c >= 97 and c <= 102)


def is_ascii_digit(c: UInt32) -> Bool:
    """An ASCII digit."""
    return c >= 48 and c <= 57


def push_utf8(mut out: List[Byte], c: UInt32):
    """Appends the UTF-8 bytes of the scalar value `c`."""
    if c < 0x80:
        out.append(Byte(c))
    elif c < 0x800:
        out.append(Byte(0xC0 | (c >> 6)))
        out.append(Byte(0x80 | (c & 0x3F)))
    elif c < 0x10000:
        out.append(Byte(0xE0 | (c >> 12)))
        out.append(Byte(0x80 | ((c >> 6) & 0x3F)))
        out.append(Byte(0x80 | (c & 0x3F)))
    else:
        out.append(Byte(0xF0 | (c >> 18)))
        out.append(Byte(0x80 | ((c >> 12) & 0x3F)))
        out.append(Byte(0x80 | ((c >> 6) & 0x3F)))
        out.append(Byte(0x80 | (c & 0x3F)))


def err(pos: TextPos, var reason: String) -> ParseError:
    """The error `reason` at `pos`."""
    return ParseError(pos, reason^)


struct Lexer(Movable):
    """Reads the tokens of a text one at a time, so that no list of them
    takes memory."""

    var text: String
    """The text, which is UTF-8."""
    var at: Int
    """The byte where the next character starts."""
    var line: Int
    """The line of `at`, from 1."""
    var line_start: Int
    """The byte where that line starts."""

    def __init__(out self, var text: String):
        """A lexer at the start of `text`."""
        self.text = text^
        self.at = 0
        self.line = 1
        self.line_start = 0

    def next_token(mut self) raises ParseError -> Token:
        """The next token, after any whitespace and comments: EOF at the end
        of the text."""
        self.skip_blanks()
        var pos = self.pos()
        var tok = self.token()
        return Token(tok^, pos)

    def pos(self) -> TextPos:
        """The position of the next character."""
        return TextPos(self.line, self.at - self.line_start + 1)

    def char_at(self, i: Int) -> Tuple[UInt32, Int]:
        """The scalar value of the character at byte `i` and its length in
        bytes; (0, 0) at the end of the text."""
        var b = self.text.as_bytes()
        if i >= len(b):
            return (UInt32(0), 0)
        var c0 = UInt32(b[i])
        if c0 < 0x80:
            return (c0, 1)
        if c0 < 0xE0:
            return (((c0 & 0x1F) << 6) | (UInt32(b[i + 1]) & 0x3F), 2)
        if c0 < 0xF0:
            return (
                ((c0 & 0x0F) << 12)
                | ((UInt32(b[i + 1]) & 0x3F) << 6)
                | (UInt32(b[i + 2]) & 0x3F),
                3,
            )
        return (
            ((c0 & 0x07) << 18)
            | ((UInt32(b[i + 1]) & 0x3F) << 12)
            | ((UInt32(b[i + 2]) & 0x3F) << 6)
            | (UInt32(b[i + 3]) & 0x3F),
            4,
        )

    def at_end(self) -> Bool:
        """Whether the text has no character left."""
        return self.at >= self.text.byte_length()

    def peek(self) -> Optional[UInt32]:
        """The next character, if any."""
        if self.at_end():
            return None
        return self.char_at(self.at)[0]

    def peek2(self) -> Optional[UInt32]:
        """The character after the next, if any."""
        if self.at_end():
            return None
        var n = self.at + self.char_at(self.at)[1]
        if n >= self.text.byte_length():
            return None
        return self.char_at(n)[0]

    def peek_is(self, c: UInt32) -> Bool:
        """Whether the next character is `c`."""
        var p = self.peek()
        return Bool(p) and p.value() == c

    def bump(mut self) -> Optional[UInt32]:
        """Moves past the next character and gives it."""
        if self.at_end():
            return None
        var cl = self.char_at(self.at)
        self.at += cl[1]
        if cl[0] == 10:
            self.line += 1
            self.line_start = self.at
        return cl[0]

    def check_outside(self, c: UInt32) raises ParseError:
        """Rejects a character that a text may not hold outside strings."""
        if not allowed_outside_strings(c):
            raise err(
                self.pos(),
                String(code_point(c), " is not allowed outside strings"),
            )

    def skip_blanks(mut self) raises ParseError:
        """Skips whitespace and comments."""
        while True:
            var p = self.peek()
            if not p:
                return
            var c = p.value()
            if c == 32 or c == 9 or c == 10:
                _ = self.bump()
            elif c == 47 and self.peek2() and self.peek2().value() == 47:
                while True:
                    var q = self.peek()
                    if not q or q.value() == 10:
                        break
                    self.check_outside(q.value())
                    _ = self.bump()
            else:
                return

    def take_digits(mut self) -> String:
        """Skips the ASCII digits that come next, and gives them."""
        var start = self.at
        while self.peek() and is_ascii_digit(self.peek().value()):
            _ = self.bump()
        return String(self.text[byte = start : self.at])

    def take_hex(mut self) -> String:
        """Skips the lowercase hexadecimal digits that come next, and gives
        them."""
        var start = self.at
        while self.peek() and is_hex_digit(self.peek().value()):
            _ = self.bump()
        return String(self.text[byte = start : self.at])

    def take_name_chars(mut self) -> String:
        """Skips the name characters that come next, and gives them."""
        var start = self.at
        while self.peek() and is_name_char(Byte(min(self.peek().value(), 255))):
            if self.peek().value() > 127:
                break
            _ = self.bump()
        return String(self.text[byte = start : self.at])

    def token(mut self) raises ParseError -> Tok:
        """The token that starts here."""
        var pos = self.pos()
        var p = self.peek()
        if not p:
            return Tok.of(EOF)
        var c = p.value()
        self.check_outside(c)
        var simple = -1
        if c == 40:
            simple = LPAREN
        elif c == 41:
            simple = RPAREN
        elif c == 123:
            simple = LBRACE
        elif c == 125:
            simple = RBRACE
        elif c == 44:
            simple = COMMA
        elif c == 58:
            simple = COLON
        elif c == 61:
            simple = EQ
        if simple >= 0:
            _ = self.bump()
            return Tok.of(simple)
        if c == 37 or c == 94:
            _ = self.bump()
            var name = self.take_name_chars()
            if name.byte_length() == 0:
                if c == 37:
                    raise err(pos, "% must be followed by a value name")
                raise err(pos, "^ must be followed by a label")
            return Tok.with_text(VALUE if c == 37 else LABEL, name^)
        if c == 64:
            return self.at_sign(pos)
        if c == 34:
            return Tok.with_text(STR, self.string())
        if c == 45 and self.peek2() and self.peek2().value() == 62:
            _ = self.bump()
            _ = self.bump()
            return Tok.of(ARROW)
        if c == 45 or is_ascii_digit(c):
            return self.number(pos)
        if c < 128 and is_word_start(Byte(c)):
            return Tok.with_text(WORD, self.take_name_chars())
        if c == 46 and self.text[byte = self.at :].startswith("..."):
            self.at += 3
            return Tok.of(ELLIPSIS)
        raise err(pos, String("unexpected character ", code_point(c)))

    def at_sign(mut self, pos: TextPos) raises ParseError -> Tok:
        """A symbol or a location reference, after `@`."""
        _ = self.bump()
        var p = self.peek()
        if p and is_ascii_digit(p.value()):
            var num_pos = self.pos()
            var digits = self.nat_digits(num_pos)
            var v: UInt64 = 0
            var fits = digits.byte_length() <= 10
            if fits:
                for d in digits.as_bytes():
                    v = v * 10 + UInt64(d - 48)
                fits = v <= UInt64(UInt32.max)
            if not fits:
                raise err(
                    num_pos,
                    String(
                        "location reference @",
                        digits,
                        " is out of range: it must be below 2^32",
                    ),
                )
            return Tok(LOCREF, String(), UInt32(v))
        if p and p.value() < 128 and is_word_start(Byte(p.value())):
            return Tok.with_text(SYM, self.take_name_chars())
        if p and p.value() == 34:
            var name = self.string()
            if is_word(name):
                raise err(
                    pos,
                    String('the symbol @"', name, '" is written @', name),
                )
            return Tok.with_text(SYM, name^)
        raise err(pos, "@ must be followed by a symbol or a location reference")

    def nat_digits(mut self, pos: TextPos) raises ParseError -> String:
        """The digits of a `nat`, which must not run into a name
        character."""
        var start = self.at
        if self.peek_is(48):
            _ = self.bump()
        else:
            _ = self.take_digits()
        self.no_name_char_after(pos)
        return String(self.text[byte = start : self.at])

    def no_name_char_after(self, pos: TextPos) raises ParseError:
        """Rejects a name character right after a number."""
        var p = self.peek()
        if p and p.value() < 128 and is_name_char(Byte(p.value())):
            raise err(
                pos,
                String(
                    "a number must not run into the name character ",
                    char_debug(p.value()),
                    ": numbers have no leading zeros",
                ),
            )

    def number(mut self, pos: TextPos) raises ParseError -> Tok:
        """An integer, or a float literal: `lexNumber` in
        `lean/Koan/Text/Lex.lean`. Every error is at the number's start."""
        var start = self.at
        var negative = self.peek_is(45)
        if negative:
            _ = self.bump()
            if not (self.peek() and is_ascii_digit(self.peek().value())):
                raise err(pos, "- must start a negative number or ->")
        var zero = self.peek_is(48)
        if zero:
            _ = self.bump()
        else:
            _ = self.take_digits()
        var p2 = self.peek2()
        if self.peek_is(46) and p2 and is_ascii_digit(p2.value()):
            _ = self.bump()
            _ = self.take_digits()
            self.exponent(pos)
            return Tok.with_text(
                FLOAT, String(self.text[byte = start : self.at])
            )
        if self.peek_is(120) and zero and not negative:
            _ = self.bump()
            if self.take_hex().byte_length() == 0:
                raise err(
                    pos, "0x must be followed by lowercase hexadecimal digits"
                )
            self.no_name_char_after(pos)
            return Tok.with_text(
                FLOAT, String(self.text[byte = start : self.at])
            )
        if negative and zero:
            raise err(pos, "-0 is not an integer")
        self.no_name_char_after(pos)
        return Tok.with_text(INT, String(self.text[byte = start : self.at]))

    def exponent(mut self, pos: TextPos) raises ParseError:
        """What may follow the fraction of a float literal: `e` and an
        integer with no leading zeros that is not `-0`, or nothing; then the
        literal ends."""
        if self.peek_is(101):
            var b = self.text.as_bytes()
            var a1 = Int(b[self.at + 1]) if self.at + 1 < len(b) else -1
            var a2 = Int(b[self.at + 2]) if self.at + 2 < len(b) else -1
            if a1 == 45 and a2 == 48:
                raise err(pos, "-0 is not an exponent")
            if a1 == 45 and a2 >= 48 and a2 <= 57:
                _ = self.bump()
                _ = self.bump()
                _ = self.nat_digits(pos)
                return
            if a1 >= 48 and a1 <= 57:
                _ = self.bump()
                _ = self.nat_digits(pos)
                return
        self.no_name_char_after(pos)

    def string(mut self) raises ParseError -> String:
        """A string, from its opening quote to its closing one."""
        var open = self.pos()
        _ = self.bump()
        var out = List[Byte]()
        while True:
            var pos = self.pos()
            var p = self.bump()
            if not p:
                raise err(open, "the string is not closed")
            var c = p.value()
            if c == 34:
                return String(from_utf8_lossy=out)
            if c == 92:
                push_utf8(out, self.escape(pos))
            elif is_escaped(c):
                raise err(
                    pos, String(code_point(c), " must be escaped in a string")
                )
            else:
                push_utf8(out, c)

    def escape(mut self, pos: TextPos) raises ParseError -> UInt32:
        """The character that an escape after `\\` writes."""
        var p = self.bump()
        if p and p.value() == 92:
            return 92
        if p and p.value() == 34:
            return 34
        if p and p.value() == 110:
            return 10
        if p and p.value() == 116:
            return 9
        if p and p.value() == 117 and self.peek_is(123):
            _ = self.bump()
            var hex = self.take_hex()
            var close = self.bump()
            if not close or close.value() != 125 or hex.byte_length() == 0:
                raise err(
                    pos,
                    (
                        "\\u{ must be followed by lowercase hexadecimal digits"
                        " and }"
                    ),
                )
            var v: UInt64 = 0
            var valid = True
            for d in hex.as_bytes():
                var digit = UInt64(d - 48) if d <= 57 else UInt64(d - 87)
                v = v * 16 + digit
                if v > UInt64(UInt32.max):
                    valid = False
                    break
            if valid and (v > 0x10FFFF or (v >= 0xD800 and v <= 0xDFFF)):
                valid = False
            if not valid:
                raise err(
                    pos,
                    String("\\u{", hex, "} is not a Unicode scalar value"),
                )
            var c = UInt32(v)
            if hex.byte_length() > 1 and hex.startswith("0"):
                raise err(
                    pos,
                    String(
                        "\\u{",
                        hex,
                        "} has a leading zero: write \\u{",
                        hex_lower(c),
                        "}",
                    ),
                )
            if c == 10 or c == 9:
                raise err(
                    pos,
                    String(
                        code_point(c),
                        " is written ",
                        char_debug(c),
                        " in a string",
                    ),
                )
            if is_escaped(c):
                return c
            raise err(
                pos,
                String(
                    code_point(c), " is written as itself, not as an escape"
                ),
            )
        raise err(pos, 'a string escape is \\\\, \\", \\n, \\t or \\u{h}')
