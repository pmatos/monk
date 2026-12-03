"""Reads a text by the grammar of a module (`lean/Koan/Text/Grammar.lean`):
the port of funk's `text/grammar.rs`, `grammar/head.rs` and
`grammar/locs.rs`.

One grammar covers every item and every op of every dialect, so this file
has no code for any particular op. Items, regions and the arguments of
attributes nest to any depth, so none of them is read by a recursive call:
an attribute's nodes go straight to its list, with the applied words still
open on a stack; a region's blocks go straight to its body's `inner`, with
the regions still open on a stack; and the bodies of items still open wait
on a stack.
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
from monk_ir.text.grammar_head import attrs, item_head, params
from monk_ir.text.grammar_locs import locs


def parse_syntax(var text: String) raises ParseError -> SModule:
    """Reads a module from its text. The tokens are read as the grammar
    needs them. A text with an error in its characters or tokens is rejected
    there, before any error of the grammar, so when the grammar fails, the
    rest of the text is still read for such an error."""
    var p = Parser(text^)
    var read: Optional[SModule] = None
    var grammar_error: Optional[ParseError] = None
    try:
        read = p.module()
    except e:
        grammar_error = e^
    p.finish_tokens()
    if grammar_error:
        raise grammar_error.value().copy()
    return read.take()


def close_app(mut nodes: List[AttrNode], idx: Int):
    """Ends the applied word at `idx`, whose arguments are the nodes after
    it: sets its number of arguments and the size of its tree."""
    var count = 0
    var c = idx + 1
    while c < len(nodes):
        count += 1
        c += nodes[c].size
    nodes[idx].args = count
    nodes[idx].size = len(nodes) - idx


def push_block(mut body: Body, region: Int, var b: Block):
    """Adds `b` at the end of the region `region`."""
    if region == ROOT:
        body.blocks.append(b^)
    else:
        body.inner[region].blocks.append(b^)


def push_op(mut body: Body, region: Int, var op: Op):
    """Adds `op` at the end of the last block of the region `region`."""
    if region == ROOT:
        body.blocks[len(body.blocks) - 1].ops.append(op^)
    else:
        ref bs = body.inner[region].blocks
        bs[len(bs) - 1].ops.append(op^)


def last_op_add_region(mut body: Body, region: Int, inner: Int):
    """Gives the last op of the region `region` the nested region
    `inner`."""
    if region == ROOT:
        ref ops = body.blocks[len(body.blocks) - 1].ops
        ops[len(ops) - 1].regions.append(inner)
    else:
        ref bs = body.inner[region].blocks
        ref ops = bs[len(bs) - 1].ops
        ops[len(ops) - 1].regions.append(inner)


def last_op_set_loc(mut body: Body, region: Int, loc: LocRef):
    """Sets the location of the last op of the region `region`."""
    if region == ROOT:
        ref ops = body.blocks[len(body.blocks) - 1].ops
        ops[len(ops) - 1].loc = loc
    else:
        ref bs = body.inner[region].blocks
        ref ops = bs[len(bs) - 1].ops
        ops[len(ops) - 1].loc = loc


struct Parser(Movable):
    """The grammar's reader: the lexer and the current token."""

    var lexer: Lexer
    var current: Token
    var lex_error: Optional[ParseError]
    """The error in the characters or tokens, once the lexer meets it. The
    current token is then EOF, so the grammar stops."""

    def __init__(out self, var text: String):
        """A reader at the start of `text`."""
        self.lexer = Lexer(text^)
        self.current = Token(Tok.of(EOF), TextPos(1, 1))
        self.lex_error = None
        self.read_token()

    def read_token(mut self):
        """Reads the next token, or the end of the text with the error that
        stops the lexer."""
        try:
            self.current = self.lexer.next_token()
        except e:
            self.current = Token(Tok.of(EOF), e.pos)
            self.lex_error = e^

    def finish_tokens(mut self) raises ParseError:
        """Reads the rest of the text, and raises its first error in the
        characters or tokens, if any."""
        while not self.lex_error and self.current.tok.kind != EOF:
            self.read_token()
        if self.lex_error:
            raise self.lex_error.take()

    def kind(self) -> Int:
        """The kind of the current token."""
        return self.current.tok.kind

    def is_word(self, w: StringSpan) -> Bool:
        """Whether the current token is the word `w`."""
        return self.kind() == WORD and self.current.tok.text == w

    def pos(self) -> TextPos:
        """Where the current token starts."""
        return self.current.pos

    def advance(mut self):
        """Moves past the current token; the end of the text stays
        current."""
        if self.current.tok.kind != EOF:
            self.read_token()

    def fail(self, expected: StringSpan) -> ParseError:
        """The error that `expected` is not what comes next."""
        return ParseError(
            self.pos(),
            String(
                "expected ", expected, ", found ", self.current.tok.describe()
            ),
        )

    def eat(mut self, kind: Int) -> Bool:
        """Takes the current token if it is of `kind`."""
        if self.kind() == kind:
            self.advance()
            return True
        return False

    def expect(mut self, kind: Int, expected: StringSpan) raises ParseError:
        """Takes a token of `kind`, or fails."""
        if not self.eat(kind):
            raise self.fail(expected)

    def text(self) -> String:
        """The text of the current token."""
        return self.current.tok.text

    def eat_word(mut self) -> Optional[String]:
        """Takes the next token when it is a word, and gives the word."""
        if self.kind() != WORD:
            return None
        var w = self.text()
        self.advance()
        return w^

    def word(
        mut self, expected: StringSpan
    ) raises ParseError -> Tuple[String, TextPos]:
        """A word, and where it stands."""
        var pos = self.pos()
        var w = self.eat_word()
        if not w:
            raise self.fail(expected)
        return (w.take(), pos)

    def keyword(mut self, kw: StringSpan) raises ParseError:
        """The word `kw`."""
        if not self.is_word(kw):
            raise self.fail(String("`", kw, "`"))
        self.advance()

    def module(mut self) raises ParseError -> SModule:
        """`module ::= dialects? target? layout? item* locs`."""
        var m = SModule()
        m.dialects = self.dialects()
        m.target = self.target()
        m.layout = self.layout()
        while True:
            if self.is_word("locs"):
                break
            if self.kind() == WORD:
                m.items.append(self.item(m))
            else:
                raise self.fail("an item or the location table, `locs { ... }`")
        m.locs = locs(self)
        self.expect(EOF, "the end of the text after the location table")
        return m^

    def dialects(mut self) raises ParseError -> List[String]:
        """`dialects ::= 'dialects' word (',' word)*`, the dialect set that
        starts a module or a body of items, or none."""
        var names = List[String]()
        if self.is_word("dialects"):
            self.advance()
            while True:
                names.append(self.word("the name of a dialect")[0])
                if not self.eat(COMMA):
                    break
        return names^

    def target(mut self) raises ParseError -> Optional[String]:
        """An optional quoted target after the dialects. A kind named
        `target` followed by an item symbol still reads as an item."""
        if not self.is_word("target"):
            return None
        self.lexer.skip_blanks()
        if self.lexer.peek() != Optional(UInt32(34)):
            return None
        self.advance()
        if self.kind() != STR:
            raise self.fail("a quoted module target")
        var name = self.text()
        self.advance()
        return name^

    def layout(mut self) raises ParseError -> List[PosType]:
        """`layout ::= 'layout' type (',' type)*`, the data layout that
        follows a module's dialect set, or none."""
        var entries = List[PosType]()
        if self.is_word("layout"):
            self.advance()
            while True:
                entries.append(self.ty())
                if not self.eat(COMMA):
                    break
        return entries^

    def item(mut self, mut m: SModule) raises ParseError -> SItem:
        """An item, with the items of its body at any depth: the bodies
        being read wait on a stack. A body of items may start with a dialect
        set (ADR-2026-11-10-1510)."""
        # The items whose body of items is open, outermost first, and the
        # items read so far in each of those bodies.
        var owners = List[SItem]()
        var lists = List[List[SItem]]()
        while True:
            var it = item_head(self)
            if self.kind() == WORD:
                it.dialects = self.dialects()
                if it.kind == "module":
                    it.target = self.target()
                owners.append(it^)
                lists.append(List[SItem]())
                if self.kind() == WORD:
                    continue
            else:
                self.blocks(it.blocks, it.at)
                self.expect(RBRACE, "} to close the item's body")
                if len(owners) == 0:
                    return it^
                lists[len(lists) - 1].append(it^)
                if self.kind() == WORD:
                    continue
            # No item follows: close each body that ends here.
            while True:
                self.expect(RBRACE, "} to close the item's body")
                var body = lists.pop()
                var owner = owners.pop()
                m.bodies.append(body^)
                owner.items = len(m.bodies) - 1
                if len(owners) == 0:
                    return owner^
                lists[len(lists) - 1].append(owner^)
                if self.kind() == WORD:
                    break

    def def_(mut self) raises ParseError -> PosDef:
        """`%x: type`."""
        var pos = self.pos()
        if self.kind() != VALUE:
            raise self.fail("a value definition, `%x: type`")
        var name = self.text()
        self.advance()
        self.expect(COLON, ": and the value's type")
        var t = self.ty()
        return PosDef(Def(name^, t.ty.copy()), DefPos(pos, t.pos))

    def body_defs(mut self, mut at: BodyPos) raises ParseError -> List[Def]:
        """The definitions of a block's arguments or an op's results, whose
        positions go to `at`."""
        var defs = List[Def]()
        while True:
            var d = self.def_()
            at.defs.append(d.pos)
            defs.append(d.def_.copy())
            if not self.eat(COMMA):
                return defs^

    def ty(mut self) raises ParseError -> PosType:
        """A type: a word, maybe applied to attributes."""
        var w = self.word("a type")
        if self.eat(LPAREN):
            var nodes: List[AttrNode] = [AttrNode(APP, w[0], 0, 0)]
            self.args_into(nodes, 0)
            return PosType(Type.app(w[0], Attr(nodes^).args()), w[1])
        return PosType(Type.word(w[0]), w[1])

    def at_attr(self) -> Bool:
        """Whether an attribute starts here."""
        var k = self.kind()
        return k == WORD or k == INT or k == STR or k == SYM or k == FLOAT

    def attr(mut self) raises ParseError -> Attr:
        """An attribute, with its arguments at any depth."""
        var nodes = List[AttrNode]()
        if self.attr_head(nodes):
            self.args_into(nodes, 0)
        return Attr(nodes^)

    def attr_head(
        mut self, mut nodes: List[AttrNode]
    ) raises ParseError -> Bool:
        """Appends the first token of an attribute: one with no arguments,
        or a word applied to arguments, whose `(` is read. Returns whether
        it is an applied word."""
        var k = self.kind()
        var text = self.text()
        if k == WORD:
            self.advance()
            if self.eat(LPAREN):
                nodes.append(AttrNode(APP, text^, 0, 0))
                return True
            nodes.append(AttrNode(A_WORD, text^, 0, 1))
            return False
        var kind: Int
        if k == INT:
            kind = A_INT
        elif k == STR:
            kind = A_STR
        elif k == SYM:
            kind = A_SYM
        elif k == FLOAT:
            kind = A_FLOAT
        else:
            raise self.fail("an attribute")
        self.advance()
        nodes.append(AttrNode(kind, text^, 0, 1))
        return False

    def args_into(
        mut self, mut nodes: List[AttrNode], owner: Int
    ) raises ParseError:
        """`attrs? ')'`, after the applied word at `owner` and its `(`: its
        arguments, with those of the applied words among them at any depth,
        whose words wait open on a stack."""
        if self.eat(RPAREN):
            close_app(nodes, owner)
            return
        var open: List[Int] = [owner]
        while True:
            var at = len(nodes)
            if self.attr_head(nodes):
                if not self.eat(RPAREN):
                    open.append(at)
                    continue
                close_app(nodes, at)
            # The attribute is whole: close each list of arguments it ends.
            while True:
                if self.eat(COMMA):
                    break
                self.expect(RPAREN, ", or ) in the attribute's arguments")
                close_app(nodes, open.pop())
                if len(open) == 0:
                    return

    def blocks(mut self, mut body: Body, mut at: BodyPos) raises ParseError:
        """`block*`, read straight into `body`: its blocks, with the blocks
        of their ops' regions at any depth, which go to its `inner` while
        the regions still open wait on a stack. The positions that decoding
        reports go to `at`."""
        var open: List[Int] = [ROOT]
        while True:
            var cur = open[len(open) - 1]
            var k = self.kind()
            if k == LABEL:
                var label = self.text()
                self.advance()
                push_block(body, cur, self.block(label^, at))
            elif (k == VALUE or k == WORD) and body.region_len(cur) > 0:
                push_op(body, cur, self.op_head(at))
                self.op_tail(body, open)
            elif len(open) == 1:
                return
            else:
                self.expect(RBRACE, "a block or } to close the region")
                _ = open.pop()
                self.op_tail(body, open)

    def block(
        mut self, var label: String, mut at: BodyPos
    ) raises ParseError -> Block:
        """`label ('(' defs ')')? ':'`, after the label: a block without its
        ops."""
        var b = Block(label^)
        if self.eat(LPAREN):
            b.params = self.body_defs(at)
            self.expect(RPAREN, ", or ) after the block's arguments")
        self.expect(COLON, ": after the block's label")
        return b^

    def op_head(mut self, mut at: BodyPos) raises ParseError -> Op:
        """`(defs '=')? word attr* operands?`: an op up to its regions."""
        var results = List[Def]()
        if self.kind() == VALUE:
            results = self.body_defs(at)
            self.expect(EQ, "= after the op's results")
        var name = self.word("an op name")
        at.ops.append(name[1])
        var op = Op(name[0], LocRef(0))
        op.results = results^
        while self.at_attr():
            op.attrs.append(self.attr())
        if self.kind() == VALUE:
            at.operands.append(self.pos())
            op.operands.append(self.text())
            self.advance()
            while self.eat(COMMA):
                if self.kind() == VALUE and len(op.succs) == 0:
                    at.operands.append(self.pos())
                    op.operands.append(self.text())
                    self.advance()
                else:
                    op.succs.append(self.succ())
        elif self.kind() == LABEL:
            op.succs.append(self.succ())
            while self.eat(COMMA):
                op.succs.append(self.succ())
        return op^

    def op_tail(
        mut self, mut body: Body, mut open: List[Int]
    ) raises ParseError:
        """`region* locref`, one step at a time, for the last op read: opens
        its next region, with the kind that a word after its `{` names, or
        ends it with its location reference."""
        var cur = open[len(open) - 1]
        if self.eat(LBRACE):
            var r = Region(List[Block]())
            r.kind = self.eat_word()
            var idx = body.add_region(r^)
            last_op_add_region(body, cur, idx)
            open.append(idx)
            return
        if self.kind() != LOCREF:
            raise self.fail("the op's location reference, such as @0")
        var loc = LocRef(self.current.tok.loc)
        self.advance()
        last_op_set_loc(body, cur, loc)

    def succ(mut self) raises ParseError -> Succ:
        """A successor: a label and the values passed to it."""
        if self.kind() != LABEL:
            raise self.fail("a successor, such as ^next")
        var s = Succ(self.text(), List[String]())
        self.advance()
        if self.eat(LPAREN):
            while True:
                if self.kind() != VALUE:
                    raise self.fail("a value passed to the successor")
                s.args.append(self.text())
                self.advance()
                if not self.eat(COMMA):
                    break
            self.expect(RPAREN, ", or ) after the successor's arguments")
        return s^
