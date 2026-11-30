"""Reads the location table (`locs` in `lean/Koan/Text/Grammar.lean`).
Its syntax is fixed, and its numbers are checked against their limits (N3)
where they stand. The port of funk's `text/grammar/locs.rs`; the parser's
cursor is `Parser`, in `grammar.mojo`.
"""

from monk_ir.ir.attr import (
    APP,
    FLOAT as A_FLOAT,
    INT as A_INT,
    STR as A_STR,
    SYM as A_SYM,
    WORD as A_WORD,
    AttrNode,
    Attr,
    Type,
)
from monk_ir.ir.body import ROOT, Block, Body, Def, Op, Region, Succ
from monk_ir.ir.location import (
    CallSite,
    LocRef,
    LocTable,
    Location,
    SourceRange,
)
from monk_ir.text.errors import ParseError, TextPos
from monk_ir.text.lexer import (
    ARROW,
    COLON,
    COMMA,
    ELLIPSIS,
    EOF,
    EQ,
    FLOAT,
    INT,
    LABEL,
    LBRACE,
    LOCREF,
    LPAREN,
    RBRACE,
    RPAREN,
    STR,
    SYM,
    VALUE,
    WORD,
    Lexer,
    Tok,
    Token,
)
from monk_ir.text.syntax import (
    BodyPos,
    DefPos,
    PosAttr,
    PosDef,
    PosType,
    SItem,
    SModule,
)
from monk_ir.text.grammar import Parser


def locs(mut p: Parser) raises ParseError -> LocTable:
    """The location table. Its syntax is fixed, and its numbers are
    checked against their limits (N3) where they stand."""
    p.keyword("locs")
    p.expect(LBRACE, "{ to open the location table")
    var table = LocTable()
    while p.kind() == LOCREF:
        var r = LocRef(p.current.tok.loc)
        p.advance()
        p.expect(EQ, "= after the location reference")
        _ = table.insert(r, location(p))
    p.expect(RBRACE, "an entry, such as `@0 = unknown`, or }")
    return table^


def location(mut p: Parser) raises ParseError -> Location:
    """A location of the table."""
    if p.kind() == STR:
        var file = p.text()
        p.advance()
        p.expect(COLON, ": after the file")
        var start_line = nat(p, "a line")
        p.expect(COLON, ":")
        var start_col = nat(p, "a column")
        p.keyword("to")
        var end_line = nat(p, "a line")
        p.expect(COLON, ":")
        var end_col = nat(p, "a column")
        return Location.range(
            SourceRange(file^, start_line, start_col, end_line, end_col)
        )
    var kw = p.word("a location")
    var kind = kw[0]
    if kind == "unknown":
        return Location.unknown()
    if (
        kind != "name"
        and kind != "callsite"
        and kind != "fused"
        and kind != "derived"
    ):
        raise ParseError(kw[1], String(kind, " is not a kind of location"))
    p.expect(LPAREN, "(")
    var loc: Location
    if kind == "name":
        if p.kind() != STR:
            raise p.fail("the name, as a string")
        loc = Location.name(p.text())
        p.advance()
    elif kind == "callsite":
        var callee = locref(p)
        p.keyword("at")
        loc = Location.call_site(CallSite(callee, locref(p)))
    elif kind == "fused":
        var locs = List[LocRef]()
        if p.kind() != RPAREN:
            locs.append(locref(p))
            while p.eat(COMMA):
                locs.append(locref(p))
        loc = Location.fused(locs^)
    else:
        loc = Location.derived(locref(p))
    p.expect(RPAREN, ")")
    return loc^


def locref(mut p: Parser) raises ParseError -> LocRef:
    """A location reference."""
    if p.kind() != LOCREF:
        raise p.fail("a location reference, such as @0")
    var r = LocRef(p.current.tok.loc)
    p.advance()
    return r


def nat(mut p: Parser, what: StringSpan) raises ParseError -> UInt32:
    """A line or a column: a `nat` below `2^32`."""
    var pos = p.pos()
    if p.kind() != INT or p.text().startswith("-"):
        raise p.fail(what)
    var digits = p.text()
    var v: UInt64 = 0
    var fits = digits.byte_length() <= 10
    if fits:
        for d in digits.as_bytes():
            v = v * 10 + UInt64(d - 48)
        fits = v <= UInt64(UInt32.max)
    if not fits:
        raise ParseError(
            pos,
            String(
                what, " ", digits, " is out of range: it must be below 2^32"
            ),
        )
    p.advance()
    return UInt32(v)
