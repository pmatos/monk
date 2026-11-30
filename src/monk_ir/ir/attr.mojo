"""Attributes and types, as generic terms (`Attr` in
`lean/Koan/Text/Grammar.lean`): the port of funk's `ir/attr.rs`.

An attribute is a constant part of an op that is not a value. Attributes and
types are written as generic terms, so a new dialect needs no new syntax and
no change to these types (G0, ADR-2026-10-29-2016).

Attributes nest to any depth. A Mojo type cannot hold itself, so an `Attr`
holds its whole tree as one list of nodes in depth-first order, each with the
size of the tree under it: the layout is canonical, so two attributes are
equal exactly when their lists are, and copying, comparing and printing take
no stack per level of nesting.
"""

from monk_ir.ir.int import Integer
from monk_ir.text.chars import print_symbol, quote

comptime WORD = 0
"""A word, such as a flag or a predicate."""
comptime INT = 1
"""An integer, of any size, held as its canonical spelling."""
comptime STR = 2
"""A string."""
comptime SYM = 3
"""A reference to a symbol, without its `@`."""
comptime APP = 4
"""A word applied to attributes."""
comptime FLOAT = 5
"""A float literal, as it is written: a decimal such as `-1.5e-7`, or `0x`
and hexadecimal digits (ADR-2026-11-11-1438)."""


@fieldwise_init
struct AttrNode(Copyable, Equatable, Movable):
    """One node of an attribute's tree."""

    var kind: Int
    """What the node is: WORD, INT, STR, SYM, APP or FLOAT."""
    var text: String
    """The word, the integer's spelling, the string, the symbol, the applied
    word or the float literal."""
    var args: Int
    """The number of arguments of an applied word; 0 for every other kind."""
    var size: Int
    """The number of nodes in the tree under this one, itself included."""


@fieldwise_init
struct Attr(Copyable, Equatable, Movable, Writable):
    """An attribute: a word such as `nsw`, an integer, a string, a symbol
    reference such as `@sum`, a word applied to attributes, such as
    `vec(4, i32)`, or a float literal, such as `1.5` or `0x7fc00000`. A
    word applied to no attributes, `h()`, is not the word `h`."""

    var nodes: List[AttrNode]
    """The nodes of the tree in depth-first order; the first is the root."""

    @staticmethod
    def leaf(kind: Int, var text: String) -> Attr:
        """The attribute of one node."""
        return Attr([AttrNode(kind, text^, 0, 1)])

    @staticmethod
    def word(var w: String) -> Attr:
        """The word attribute `w`."""
        return Attr.leaf(WORD, w^)

    @staticmethod
    def int(v: Int128) -> Attr:
        """The integer attribute `v`."""
        return Attr.leaf(INT, String(v))

    @staticmethod
    def integer(v: Integer) -> Attr:
        """The integer attribute `v`."""
        return Attr.leaf(INT, v.text)

    @staticmethod
    def string(var s: String) -> Attr:
        """The string attribute `s`."""
        return Attr.leaf(STR, s^)

    @staticmethod
    def sym(var s: String) -> Attr:
        """The reference to the symbol `s`, written `@s`."""
        return Attr.leaf(SYM, s^)

    @staticmethod
    def float(var s: String) -> Attr:
        """The float literal spelled `s`."""
        return Attr.leaf(FLOAT, s^)

    @staticmethod
    def app(var h: String, args: List[Attr]) -> Attr:
        """The word `h` applied to `args`."""
        var size = 1
        for a in args:
            size += len(a.nodes)
        var nodes = List[AttrNode](capacity=size)
        nodes.append(AttrNode(APP, h^, len(args), size))
        for a in args:
            nodes.extend(a.nodes.copy())
        return Attr(nodes^)

    def kind(self) -> Int:
        """What the root is: WORD, INT, STR, SYM, APP or FLOAT."""
        return self.nodes[0].kind

    def text(self) -> String:
        """The root's text: the word, the integer's spelling, the string,
        the symbol, the applied word or the float literal."""
        return self.nodes[0].text

    def is_word(self, w: StringSpan) -> Bool:
        """Whether the attribute is the word `w`."""
        return self.kind() == WORD and self.nodes[0].text == w

    def is_app(self, h: StringSpan) -> Bool:
        """Whether the attribute is the word `h` applied to attributes."""
        return self.kind() == APP and self.nodes[0].text == h

    def as_integer(self) -> Optional[Integer]:
        """The integer that the attribute is, if it is one."""
        if self.kind() != INT:
            return None
        return Integer(self.nodes[0].text)

    def arg_count(self) -> Int:
        """The number of arguments of an applied word; 0 for any other."""
        return self.nodes[0].args

    def child(self, node: Int, i: Int) -> Int:
        """The index of the argument at `i` of the node at `node`."""
        var c = node + 1
        for _ in range(i):
            c += self.nodes[c].size
        return c

    def sub(self, node: Int) -> Attr:
        """A copy of the tree under the node at `node`."""
        var end = node + self.nodes[node].size
        return Attr(List[AttrNode](self.nodes[node:end]))

    def arg(self, i: Int) -> Attr:
        """A copy of the argument at `i` of an applied word."""
        return self.sub(self.child(0, i))

    def args(self) -> List[Attr]:
        """Copies of the arguments of an applied word, in order."""
        var out = List[Attr](capacity=self.arg_count())
        var c = 1
        for _ in range(self.arg_count()):
            out.append(self.sub(c))
            c += self.nodes[c].size
        return out^

    def app_args(self, h: StringSpan) -> Optional[List[Attr]]:
        """The arguments, if the attribute is the word `h` applied to some."""
        if not self.is_app(h):
            return None
        return self.args()

    def write_to(self, mut writer: Some[Writer]):
        """Writes the attribute's canonical text (`Print.lean`)."""
        # The arguments left to write of each applied word that is open.
        var left = List[Int]()
        for i in range(len(self.nodes)):
            ref n = self.nodes[i]
            if n.kind == WORD or n.kind == INT or n.kind == FLOAT:
                writer.write(n.text)
            elif n.kind == STR:
                writer.write(quote(n.text))
            elif n.kind == SYM:
                writer.write(print_symbol(n.text))
            else:
                writer.write(n.text, "(")
            if n.kind == APP and n.args > 0:
                left.append(n.args)
                continue
            if n.kind == APP:
                writer.write(")")
            # The node is done: close every applied word that it ends.
            while len(left) > 0:
                left[len(left) - 1] -= 1
                if left[len(left) - 1] > 0:
                    writer.write(", ")
                    break
                _ = left.pop()
                writer.write(")")


@fieldwise_init
struct Type(Copyable, Equatable, Movable, Writable):
    """A type, as written in text: a word such as `i32`, or a word applied
    to attributes. Which terms are types, and which types are valid, is up
    to the dialects in the registry: the core dialect's `iN` and `ptr` are
    one dialect's types, not the whole type system."""

    var name: String
    """The word that heads the type, such as `i32`."""
    var args: Optional[List[Attr]]
    """The attributes the word is applied to, if it is applied."""

    @staticmethod
    def word(var w: String) -> Type:
        """The type written as the word `w`."""
        return Type(w^, None)

    @staticmethod
    def app(var h: String, var args: List[Attr]) -> Type:
        """The type written as the word `h` applied to `args`."""
        return Type(h^, args^)

    def write_to(self, mut writer: Some[Writer]):
        """Writes the type's canonical text."""
        writer.write(self.name)
        if self.args:
            writer.write("(")
            write_commas(writer, self.args.value())
            writer.write(")")


def write_commas[T: Writable](mut writer: Some[Writer], items: List[T]):
    """Writes `items` separated by `, `."""
    for i in range(len(items)):
        if i > 0:
            writer.write(", ")
        writer.write(items[i])
