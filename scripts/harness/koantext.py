"""The functions and ops of a koan module, read from its text, for the
coverage matrix (ADR-2026-11-03-0557) and scripted native worlds.

It reads the grammar of the text-format chapter, `lean/Koan/Text/Grammar.lean`
and `lean/Koan/Text/Lexical.lean`: one production for every op, so the reader
knows no op by name. It keeps what the matrix needs of each op: its name, its
attributes, and the types of its operands, results and successor arguments;
`Function.callees` takes the callee of each `call`. It reads the functions
of every nested module too, each named by the path of its modules as a
test's `func` writes it, `@dev::@k` (pmatos/funk#406). It reads the corpus's canonical
modules, which both tools accept, and so checks no rule of validation; a
text it cannot read is an error.
"""

import re
from dataclasses import dataclass, field

# A number: an integer, or a float literal with its exponent's sign
# (ADR-2026-11-11-1438). Any name characters after it are read with it.
NUMBER = re.compile(r"-?\d*(?:\.\d+e-\d+)?", re.ASCII)
NAMECHARS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_."
PUNCT = "(){},:="
# The kinds of token that start an attribute.
ATTR_START = ("word", "int", "string", "symbol")


class TextError(Exception):
    pass


@dataclass(frozen=True)
class Token:
    kind: str
    text: str
    line: int


@dataclass(frozen=True)
class Op:
    """One op: `attrs` as written, `operands` and `results` as types, and
    `successors` as the types that each successor passes."""

    name: str
    attrs: tuple[str, ...]
    operands: tuple[str, ...]
    results: tuple[str, ...]
    successors: tuple[tuple[str, ...], ...]


@dataclass(frozen=True)
class Header:
    """The signature as written, including the ABI attributes at each position."""

    symbol: str
    params: tuple[tuple[str, str], ...]
    param_attrs: tuple[tuple[str, ...], ...]
    results: tuple[str, ...]
    result_attrs: tuple[tuple[str, ...], ...]
    variadic: bool
    nocallback: bool = False


@dataclass(frozen=True)
class Function:
    """`symbol` is the function's path: the symbols of the modules that
    hold it, then its own, joined by `::`, and `scope` that path up to its
    own symbol, `@dev::` for `@dev::@k` and empty at the top level."""

    symbol: str
    params: tuple[str, ...]
    results: tuple[str, ...]
    ops: tuple[Op, ...]
    scope: str = ""
    exported: bool = False
    param_attrs: tuple[tuple[str, ...], ...] = ()
    result_attrs: tuple[tuple[str, ...], ...] = ()

    def callees(self) -> set[str]:
        """The paths of the functions it calls: a call or a tail call refers
        to an item of its own symbol table (ADR-2026-11-10-1510)."""
        return {
            self.scope + o.attrs[0]
            for o in self.ops
            if o.name in ("call", "tail_call") and o.attrs
        }


@dataclass(frozen=True)
class TopLevelItems:
    """The root symbol table, excluding every nested module's items.

    Functions keep source order; declarations and globals keep dictionary
    insertion order and replacement behavior. These orders determine the
    native world's item ordinals. Symbols and attributes retain their text
    spelling. The dictionaries belong to this result, with no reader state.
    """

    functions: tuple[Function, ...]
    declarations: dict[str, Header]
    globals: dict[str, tuple[str, ...]]
    aggregates: dict[str, tuple[str, ...]] = field(default_factory=dict)
    """Each top-level aggregate's attributes as written, which the native
    world reads to pass it by value (`world_aggregates.py`)."""


def tokens(text: str) -> list[Token]:
    """The tokens of a text: `value`, `label`, `symbol`, `locref`, `word`,
    `int`, `string` and punctuation. A symbol keeps its spelling, quoted or
    not, as a test's `func` writes it."""
    out, i, line = [], 0, 1
    while i < len(text):
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
        elif c in " \t":
            i += 1
        elif text.startswith("//", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        elif c == '"':
            end = string_end(text, i, line)
            out.append(Token("string", text[i:end], line))
            i = end
        elif c in "%^@":
            kind, end = sigil(text, i, line)
            out.append(Token(kind, text[i:end], line))
            i = end
        elif text.startswith("->", i):
            out.append(Token("->", "->", line))
            i += 2
        elif text.startswith("...", i):
            out.append(Token("...", "...", line))
            i += 3
        elif c in PUNCT:
            out.append(Token(c, c, line))
            i += 1
        elif c.isascii() and (c.isdigit() or c == "-"):
            end = names_end(text, max(NUMBER.match(text, i).end(), i + 1))
            out.append(Token("int", text[i:end], line))
            i = end
        elif c.isascii() and (c.isalpha() or c == "_"):
            end = names_end(text, i)
            out.append(Token("word", text[i:end], line))
            i = end
        else:
            raise TextError(f"line {line}: cannot read {c!r}")
    return out


def names_end(text: str, i: int) -> int:
    while i < len(text) and text[i] in NAMECHARS:
        i += 1
    return i


def string_end(text: str, i: int, line: int) -> int:
    """The index just past the string that starts at `i`."""
    i += 1
    while i < len(text) and text[i] != '"':
        if text[i] == "\n":
            break
        i += 2 if text[i] == "\\" else 1
    if i >= len(text) or text[i] != '"':
        raise TextError(f"line {line}: a string does not end")
    return i + 1


def sigil(text: str, i: int, line: int) -> tuple[str, int]:
    """The kind and end of a value, label, symbol or location reference."""
    c, j = text[i], i + 1
    if c == "@" and text.startswith('"', j):
        return "symbol", string_end(text, j, line)
    end = names_end(text, j)
    if end == j:
        raise TextError(f"line {line}: {c} names nothing")
    if c == "@":
        return ("locref" if text[j].isdigit() else "symbol"), end
    return ("value" if c == "%" else "label"), end


class Reader:
    def __init__(self, text: str):
        self.toks = tokens(text)
        self.declarations: dict[str, Header] = {}
        self.globals: dict[str, tuple[str, ...]] = {}
        self.aggregates: dict[str, tuple[str, ...]] = {}
        self.i = 0

    def peek(self) -> Token | None:
        return self.toks[self.i] if self.i < len(self.toks) else None

    def at(self, kind: str) -> bool:
        t = self.peek()
        return t is not None and t.kind == kind

    def take(self, kind: str) -> Token:
        t = self.peek()
        if t is None or t.kind != kind:
            where = "the end" if t is None else f"line {t.line}, {t.text!r}"
            raise TextError(f"{where}: expected {kind}")
        self.i += 1
        return t

    def module(self) -> list[Function]:
        found = self.items()
        self.take("word")
        self.take("{")
        while not self.at("}"):
            self.i += 1
            if self.peek() is None:
                raise TextError("the location table does not end")
        self.take("}")
        if self.peek() is not None:
            raise TextError(f"line {self.peek().line}: text after the location table")
        return found

    def items(self, scope: str = "") -> list[Function]:
        """The functions of a symbol table whose path is `scope`, and of
        each module nested in it: its dialect set, if it has one, its data
        layout, if it has one, then its items. A nested module's functions
        are in its own table, which no call of this one reaches
        (ADR-2026-11-10-1510), so they are named by their path. The layout
        says nothing that the matrix counts, so its entries are skipped
        (ADR-2026-11-12-1821), and so are aggregates' layouts
        (ADR-2026-11-16-1546) and globals (ADR-2026-11-09-1546). A call to an
        external declaration contributes its op but has no body to visit."""
        if self.at("word") and self.peek().text == "dialects":
            self.take("word")
            self.take("word")
            while self.at(","):
                self.take(",")
                self.take("word")
        if (
            self.at("word")
            and self.peek().text == "target"
            and self.i + 1 < len(self.toks)
            and self.toks[self.i + 1].kind == "string"
        ):
            self.take("word")
            self.take("string")
        if self.at("word") and self.peek().text == "layout":
            self.take("word")
            self.entry()
            while self.at(","):
                self.take(",")
                self.entry()
        found = []
        while self.at("word") and self.peek().text != "locs":
            if self.peek().text == "module":
                found += self.nested(scope)
            elif self.peek().text in ("aggregate", "global"):
                self.empty_item(scope)
            elif self.peek().text == "extern":
                header = self.declaration()
                self.declarations[scope + header.symbol] = header
            else:
                found.append(self.item(scope))
        return found

    def entry(self) -> None:
        """Skips an entry of the data layout: a word applied to attributes."""
        self.take("word")
        self.take("(")
        depth = 1
        while depth:
            t = self.peek()
            if t is None:
                raise TextError("an entry of the data layout does not end")
            depth += {"(": 1, ")": -1}.get(t.kind, 0)
            self.i += 1

    def empty_item(self, scope: str) -> None:
        kind = self.take("word").text
        symbol = self.take("symbol").text
        self.take("(")
        self.take(")")
        attrs = []
        while not self.at("{"):
            attrs.append(self.attr())
        self.take("{")
        self.take("}")
        if kind == "global" and not scope:
            self.globals[symbol] = tuple(attrs)
        if kind == "aggregate" and not scope:
            self.aggregates[symbol] = tuple(attrs)

    def declaration(self) -> Header:
        self.take("word")
        nocallback = self.at("word") and self.peek().text == "nocallback"
        if nocallback:
            self.take("word")
        header = self.header(nocallback=nocallback)
        self.take("{")
        self.take("}")
        return header

    def header(self, *, nocallback=False) -> Header:
        """Read a function or declaration, up to its opening brace."""
        symbol = self.take("symbol").text
        self.take("(")
        params, param_attrs = [], []
        variadic = False
        while not self.at(")"):
            if self.at("..."):
                self.take("...")
                variadic = True
                break
            params.append(self.define())
            param_attrs.append(self.marks())
            if not self.at(","):
                break
            self.take(",")
            if self.at(")"):
                raise TextError(f"{symbol}: expected a parameter after comma")
        self.take(")")
        results, result_attrs = [], []
        if self.at("->"):
            self.take("->")
            while True:
                results.append(self.type())
                result_attrs.append(self.marks())
                if not self.at(","):
                    break
                self.take(",")
        return Header(
            symbol,
            tuple(params),
            tuple(param_attrs),
            tuple(results),
            tuple(result_attrs),
            variadic,
            nocallback,
        )

    def nested(self, scope: str) -> list[Function]:
        """The functions of a nested module, in the table `scope`."""
        self.take("word")
        symbol = self.take("symbol").text
        self.take("(")
        self.take(")")
        self.take("{")
        found = self.items(f"{scope}{symbol}::")
        self.take("}")
        return found

    def item(self, scope: str = "") -> Function:
        kind = self.take("word")
        if kind.text != "func":
            raise TextError(f"line {kind.line}: an item of kind {kind.text}")
        exported = self.at("word") and self.peek().text == "export"
        if exported:
            self.take("word")
        header = self.header()
        symbol = scope + header.symbol
        self.take("{")
        defined, ops = list(header.params), []
        while self.at("label"):
            self.take("label")
            if self.at("("):
                self.take("(")
                defined += self.defs()
                self.take(")")
            self.take(":")
            while not self.at("label") and not self.at("}"):
                op, made = self.op()
                ops.append(op)
                defined += made
        self.take("}")
        env = dict(defined)
        if len(env) != len(defined):
            raise TextError(f"{symbol} defines a value twice")
        return Function(
            symbol,
            tuple(t for _, t in header.params),
            header.results,
            tuple(typed(o, env, symbol) for o in ops),
            scope,
            exported,
            header.param_attrs,
            header.result_attrs,
        )

    def defs(self) -> tuple[tuple[str, str], ...]:
        out = [self.define()]
        while self.at(","):
            self.take(",")
            out.append(self.define())
        return tuple(out)

    def define(self) -> tuple[str, str]:
        name = self.take("value").text
        self.take(":")
        return name, self.type()

    def marks(self) -> tuple[str, ...]:
        """The attributes following a parameter or result type."""
        out = []
        while (t := self.peek()) is not None and t.kind in ATTR_START:
            out.append(self.attr())
        return tuple(out)

    def type(self) -> str:
        return self.attr()

    def attr(self) -> str:
        t = self.peek()
        if t is None or t.kind not in ATTR_START:
            raise TextError(f"line {t.line if t else '?'}: expected an attribute")
        self.i += 1
        if t.kind == "word" and self.at("("):
            self.take("(")
            args = []
            while not self.at(")"):
                args.append(self.attr())
                if not self.at(")"):
                    self.take(",")
            self.take(")")
            return f"{t.text}({', '.join(args)})"
        return t.text

    def op(self) -> tuple[Op, tuple[tuple[str, str], ...]]:
        """An op, with its operands and successor arguments as names, and
        the values it defines."""
        made: tuple[tuple[str, str], ...] = ()
        if self.at("value"):
            made = self.defs()
            self.take("=")
        name = self.take("word").text
        attrs = []
        while self.peek() and self.peek().kind in ATTR_START:
            attrs.append(self.attr())
        operands, successors = [], []
        while self.at("value") or self.at("label"):
            if self.at("value"):
                operands.append(self.take("value").text)
            else:
                successors.append(self.successor())
            if self.at(","):
                self.take(",")
        if self.at("{"):
            raise TextError(f"line {self.peek().line}: an op with a region")
        self.take("locref")
        op = Op(
            name,
            tuple(attrs),
            tuple(operands),
            tuple(t for _, t in made),
            tuple(successors),
        )
        return op, made

    def successor(self) -> tuple[str, ...]:
        self.take("label")
        passed = []
        if self.at("("):
            self.take("(")
            passed.append(self.take("value").text)
            while self.at(","):
                self.take(",")
                passed.append(self.take("value").text)
            self.take(")")
        return tuple(passed)


def typed(op: Op, env: dict[str, str], symbol: str) -> Op:
    """`op` with the names of its operands and successor arguments replaced
    by their types."""

    def ty(name: str) -> str:
        if name not in env:
            raise TextError(f"{symbol}: {name} is not defined")
        return env[name]

    return Op(
        op.name,
        op.attrs,
        tuple(ty(v) for v in op.operands),
        op.results,
        tuple(tuple(ty(v) for v in s) for s in op.successors),
    )


def read_items(text: str) -> tuple[dict[str, Function], set[str]]:
    """Definitions and declared callees, qualified by their enclosing modules."""
    reader = Reader(text)
    functions = {f.symbol: f for f in reader.module()}
    return functions, set(reader.declarations)


def read_declared(text: str) -> tuple[dict[str, Function], dict[str, Header]]:
    """Definitions and declared callees with their signatures, qualified by
    their enclosing modules."""
    reader = Reader(text)
    functions = {f.symbol: f for f in reader.module()}
    return functions, dict(reader.declarations)


def read_top_level(text: str) -> TopLevelItems:
    """Read the complete text before returning its root symbol table.

    Nested items are still parsed and can raise TextError, as can an absent
    or unfinished location table or trailing text. Coverage's read() and
    read_items() retain every nested function and declaration path instead.
    """
    reader = Reader(text)
    functions = tuple(f for f in reader.module() if not f.scope)
    declarations = {
        name: header
        for name, header in reader.declarations.items()
        if name == header.symbol
    }
    return TopLevelItems(functions, declarations, reader.globals, reader.aggregates)


def read(text: str) -> dict[str, Function]:
    """The functions of a module's text and of its nested modules, by path
    as text writes it."""
    return read_items(text)[0]
