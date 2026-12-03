"""The head of an item: its kind, symbol, parameters, results and
attributes (`itemHead` in `lean/Koan/Text/Grammar.lean`). The port of
funk's `text/grammar/head.rs`; the parser's cursor is `Parser`, in
`grammar.mojo`.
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


def item_head(mut p: Parser) raises ParseError -> SItem:
    """Read an item through the opening brace. The kind and optional
    `func export` or `extern nocallback` marker precede the symbol and signature (`readItem` in `lean/Koan/Text/Read.lean`). The
    attributes after the last result are the item's."""
    var kind = p.word("an item kind")
    var exported = kind[0] == "func" and p.is_word("export")
    var nocallback = kind[0] == "extern" and p.is_word("nocallback")
    if exported or nocallback:
        p.advance()
    if p.kind() != SYM:
        raise p.fail("the item's symbol")
    var s = SItem(kind[0], kind[1], p.text())
    s.exported = exported
    s.nocallback = nocallback
    p.advance()
    p.expect(LPAREN, "( and the item's parameters")
    if p.kind() != RPAREN:
        params(p, s)
    p.expect(RPAREN, ")")
    var result_attrs = List[List[PosAttr]]()
    if p.eat(ARROW):
        while True:
            s.results.append(p.ty())
            result_attrs.append(attrs(p))
            if not p.eat(COMMA):
                break
    var attrs = attrs(p)
    if len(result_attrs) > 0:
        var last = result_attrs.pop()
        for a in attrs:
            last.append(a.copy())
        attrs = last^
    s.result_attrs = result_attrs^
    s.attrs = attrs^
    p.expect(LBRACE, "{ and the item's body")
    return s^


def params(mut p: Parser, mut s: SItem) raises ParseError:
    """`...` alone, or parameters separated by commas, which may end in
    `, ...`."""
    if p.kind() == ELLIPSIS:
        s.variadic = p.pos()
        p.advance()
        return
    while True:
        s.params.append(p.def_())
        s.param_attrs.append(attrs(p))
        if not p.eat(COMMA):
            return
        if p.kind() == ELLIPSIS:
            s.variadic = p.pos()
            p.advance()
            return


def attrs(mut p: Parser) raises ParseError -> List[PosAttr]:
    """The attributes that start here, each with its position."""
    var out = List[PosAttr]()
    while p.at_attr():
        var pos = p.pos()
        out.append(PosAttr(p.attr(), pos))
    return out^
