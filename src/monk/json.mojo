"""A small JSON writer for monk's reports: the port of funk's `json.rs`.

funk's `Json` is a tree of values that `render` writes out. Mojo has no
recursive union, so here a value holds its compact text, written when the
value is built: an array or an object writes the texts of its members.
"""

from monk_ir.text.chars import hex_lower, is_escaped


@fieldwise_init
struct Json(Copyable, Equatable, Movable, Writable):
    """A JSON value, held as its compact JSON text."""

    var text: String
    """The value as compact JSON text."""

    @staticmethod
    def null() -> Json:
        """The value `null`."""
        return Json("null")

    @staticmethod
    def bool_(b: Bool) -> Json:
        """A boolean."""
        return Json("true" if b else "false")

    @staticmethod
    def num(n: UInt64) -> Json:
        """A number."""
        return Json(String(n))

    @staticmethod
    def str(s: StringSpan) -> Json:
        """A string value."""
        var out = String('"')
        escape(out, s)
        out += '"'
        return Json(out^)

    @staticmethod
    def arr(items: List[Json]) -> Json:
        """An array of `items`."""
        var out = String("[")
        for i in range(len(items)):
            if i > 0:
                out += ","
            out += items[i].text
        out += "]"
        return Json(out^)

    @staticmethod
    def obj(fields: List[Field]) -> Json:
        """An object of `fields`, in order."""
        var out = String("{")
        for i in range(len(fields)):
            if i > 0:
                out += ","
            out += Json.str(fields[i].key).text
            out += ":"
            out += fields[i].value.text
        out += "}"
        return Json(out^)

    def render(self) -> String:
        """The value as compact JSON text."""
        return self.text

    def write_to(self, mut writer: Some[Writer]):
        """Writes the value as compact JSON text."""
        writer.write(self.text)


@fieldwise_init
struct Field(Copyable, Movable):
    """A field of a JSON object: its key and its value."""

    var key: String
    """The field's name."""
    var value: Json
    """The field's value."""


def escape(mut out: String, s: StringSpan):
    """Writes the characters of `s` as they appear inside a JSON string.
    Every character that a koan string escapes, such as a control or a
    bidirectional override, is escaped here too, so a report carries no
    hidden characters. Runs of characters that need no escape are written
    whole."""
    var unwritten = 0
    var i = 0
    for cp in s.codepoints():
        var c = cp.to_u32()
        var width = cp.utf8_byte_length()
        var short: StaticString
        if c == 34:
            short = '\\"'
        elif c == 92:
            short = "\\\\"
        elif c == 10:
            short = "\\n"
        elif c == 9:
            short = "\\t"
        elif c == 13:
            short = "\\r"
        elif is_escaped(c):
            short = ""
        else:
            i += width
            continue
        out += s[byte=unwritten:i]
        unwritten = i + width
        if short.byte_length() > 0:
            out += short
        else:
            for unit in utf16_units(c):
                out += "\\u"
                var h = hex_lower(unit)
                for _ in range(4 - h.byte_length()):
                    out += "0"
                out += h
        i += width
    out += s[byte = unwritten : s.byte_length()]


def utf16_units(c: UInt32) -> List[UInt32]:
    """The UTF-16 code units of the code point `c`."""
    if c < 0x10000:
        return [c]
    var v = c - 0x10000
    return [0xD800 + (v >> 10), 0xDC00 + (v & 0x3FF)]
