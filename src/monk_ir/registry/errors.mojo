"""Why a dialect could not be registered: each check of `Registry.register`
that fails. The port of funk's `registry/error.rs` and the errors of
`registry/item_kind.rs`.
"""

from monk_ir.text.chars import hex_lower
from monk_ir.text.debug_escapes import debug_escaped_ranges, is_debug_escaped


def rust_debug(s: StringSpan) -> String:
    """`s` as Rust's `{:?}` writes a string, which funk's messages use:
    quoted, with `"` and `\\` escaped, the line feed, the carriage return
    and the tab as `\\n`, `\\r` and `\\t`, the null as `\\0`, and every other
    character that Rust's `Debug` escapes as `\\u{h}`: controls, private
    use, unassigned code points, grapheme extenders, default ignorables and
    white space other than the space."""
    var ranges = debug_escaped_ranges()
    var out = String('"')
    for cp in s.codepoints():
        var n = cp.to_u32()
        if n == 34:
            out += '\\"'
        elif n == 92:
            out += "\\\\"
        elif n == 10:
            out += "\\n"
        elif n == 13:
            out += "\\r"
        elif n == 9:
            out += "\\t"
        elif n == 0:
            out += "\\0"
        elif is_debug_escaped(n, ranges):
            out += String("\\u{", hex_lower(n), "}")
        else:
            out += String(cp)
    out += '"'
    return out^


@fieldwise_init
struct RegistryError(Copyable, Equatable, Movable, Writable):
    """Why a dialect could not be registered: one of the kinds below, the
    dialect and the word at fault."""

    var kind: Int
    """One of the constants below."""
    var dialect: String
    """The dialect being registered, or the dialect named."""
    var word: String
    """The dependency, op or kind at fault, when there is one."""

    comptime DIALECT_NAME_NOT_A_PREFIX = 0
    """The dialect's name is not a word with no `.`."""
    comptime DUPLICATE_DIALECT = 1
    """A dialect of this name is already registered."""
    comptime MISSING_DEPENDENCY = 2
    """The dialect depends on one that is not registered."""
    comptime OP_OUTSIDE_DIALECT = 3
    """The op's name does not name the dialect that registers it."""
    comptime DUPLICATE_OP = 4
    """An op of this name is already registered."""
    comptime OP_NAME_NOT_A_WORD = 5
    """The op's name is not a word."""
    comptime KIND_NOT_A_WORD = 6
    """The region kind is not a word."""
    comptime KIND_OUTSIDE_DIALECT = 7
    """The region kind does not name the dialect that registers it."""
    comptime DUPLICATE_KIND = 8
    """A region kind of this name is already registered."""
    comptime ITEM_KIND_NOT_A_WORD = 9
    """The kind of item is not a word."""
    comptime ITEM_KIND_OUTSIDE_DIALECT = 10
    """The kind of item does not name the dialect that registers it."""
    comptime DUPLICATE_ITEM_KIND = 11
    """A kind of item of this name is already registered."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes the message that funk's `Display` writes."""
        var d = self.dialect
        var w = self.word
        if self.kind == Self.DIALECT_NAME_NOT_A_PREFIX:
            writer.write(
                "dialect name ", rust_debug(d), " is not a word without a dot"
            )
        elif self.kind == Self.DUPLICATE_DIALECT:
            writer.write("dialect ", d, " is already registered")
        elif self.kind == Self.MISSING_DEPENDENCY:
            writer.write(
                "dialect ", d, " depends on ", w, ", which is not registered"
            )
        elif self.kind == Self.OP_OUTSIDE_DIALECT and d == "core":
            writer.write("op ", w, " of the core is not a bare word")
        elif self.kind == Self.OP_OUTSIDE_DIALECT:
            writer.write(
                "op ", w, " of dialect ", d, " is not written ", d, ".WORD"
            )
        elif self.kind == Self.DUPLICATE_OP:
            writer.write("op ", w, " is already registered")
        elif self.kind == Self.OP_NAME_NOT_A_WORD:
            writer.write("op name ", rust_debug(w), " is not a word")
        elif self.kind == Self.KIND_NOT_A_WORD:
            writer.write("region kind ", rust_debug(w), " is not a word")
        elif self.kind == Self.KIND_OUTSIDE_DIALECT:
            writer.write(
                "region kind ",
                w,
                " of dialect ",
                d,
                " is not written ",
                d,
                ".WORD",
            )
        elif self.kind == Self.DUPLICATE_KIND:
            writer.write("region kind ", w, " is already registered")
        elif self.kind == Self.ITEM_KIND_NOT_A_WORD:
            writer.write("kind of item ", rust_debug(w), " is not a word")
        elif self.kind == Self.ITEM_KIND_OUTSIDE_DIALECT:
            writer.write(
                "kind of item ",
                w,
                " of dialect ",
                d,
                " is not written ",
                d,
                ".WORD",
            )
        else:
            writer.write("kind of item ", w, " is already registered")
