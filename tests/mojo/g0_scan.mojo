"""A small lexer for G0's source check (`test_g0.mojo`): the strings,
identifiers and punctuation of a source, without its comments, and without
the items it compiles only for its own unit tests. The port of funk's
`crates/funk-ir/tests/g0_scan/mod.rs`, whose lexer reads Rust, with a lexer
of Mojo beside it, since monk's own sources are Mojo: `mojo_tokens` and
`union_cases` read Mojo as `tokens` and `enum_variants` read Rust."""

comptime QUOTE = 34
"""The code point of `"`."""
comptime APOSTROPHE = 39
"""The code point of `'`."""
comptime BACKSLASH = 92
"""The code point of the backslash."""
comptime HASH = 35
"""The code point of `#`."""
comptime LINE_FEED = 10
"""The code point of the line feed."""


__union Tok(Copyable, Equatable, Movable):
    """A token of code."""

    case str(String)
    """A string literal's text between its quotes, escapes as written."""
    case ident(String)
    """An identifier or keyword."""
    case punct(String)
    """Any other character that is not part of a number or a char literal."""


def is_punct(t: Tok, c: StringSpan) -> Bool:
    """Whether `t` is the punctuation `c`."""
    match t:
        case .punct(p):
            return p == c
        case _:
            return False


def is_ident(t: Tok, w: StringSpan) -> Bool:
    """Whether `t` is the identifier `w`."""
    match t:
        case .ident(i):
            return i == w
        case _:
            return False


def ident_of(t: Tok) -> Optional[String]:
    """The identifier that `t` is, if it is one."""
    match t:
        case .ident(i):
            return i
        case _:
            return None


def str_of(t: Tok) -> Optional[String]:
    """The text of the string literal that `t` is, if it is one."""
    match t:
        case .str(s):
            return s
        case _:
            return None


def punct_at(ts: List[Tok], k: Int, c: StringSpan) -> Bool:
    """Whether there is a token at `k` and it is the punctuation `c`."""
    return k >= 0 and k < len(ts) and is_punct(ts[k], c)


def ident_at(ts: List[Tok], k: Int, w: StringSpan) -> Bool:
    """Whether there is a token at `k` and it is the identifier `w`."""
    return k >= 0 and k < len(ts) and is_ident(ts[k], w)


def opens(t: Tok) -> Bool:
    """Whether `t` is `{`, `(` or `[`."""
    return is_punct(t, "{") or is_punct(t, "(") or is_punct(t, "[")


def closes(t: Tok) -> Bool:
    """Whether `t` is `}`, `)` or `]`."""
    return is_punct(t, "}") or is_punct(t, ")") or is_punct(t, "]")


def chars(src: StringSpan) -> List[Int]:
    """The code points of `src`."""
    var out = List[Int]()
    for cp in src.codepoints():
        out.append(Int(cp.to_u32()))
    return out^


def is_whitespace(c: Int) -> Bool:
    """Whether `c` is white space, as Rust's `char::is_whitespace` says."""
    return (
        (c >= 9 and c <= 13)
        or c == 32
        or c == 0x85
        or c == 0xA0
        or c == 0x1680
        or (c >= 0x2000 and c <= 0x200A)
        or c == 0x2028
        or c == 0x2029
        or c == 0x202F
        or c == 0x205F
        or c == 0x3000
    )


def is_ascii_digit(c: Int) -> Bool:
    """Whether `c` is an ASCII digit."""
    return c >= 48 and c <= 57


def is_alphabetic(c: Int) -> Bool:
    """Whether `c` is a letter: an ASCII letter, or any character beyond
    ASCII that is not white space. Rust asks Unicode's `Alphabetic`; code
    writes no other character beyond ASCII outside its strings and
    comments."""
    return (
        (c >= 65 and c <= 90)
        or (c >= 97 and c <= 122)
        or (c >= 0x80 and not is_whitespace(c))
    )


def is_alphanumeric(c: Int) -> Bool:
    """Whether `c` is a letter or a digit."""
    return is_alphabetic(c) or is_ascii_digit(c)


def at(cs: List[Int], i: Int, s: StringSpan) -> Bool:
    """Whether the code points of `s` start at `i`."""
    var k = i
    for cp in s.codepoints():
        if k >= len(cs) or cs[k] != Int(cp.to_u32()):
            return False
        k += 1
    return True


def text_of(cs: List[Int], start: Int, end: Int) -> String:
    """The text of the code points from `start` up to `end`."""
    var s = String()
    for k in range(start, min(end, len(cs))):
        s += chr(cs[k])
    return s^


def string(cs: List[Int], var i: Int) -> Tuple[String, Int]:
    """The text of a string whose opening quote ends before `i`, and the
    index after its closing quote."""
    var s = String()
    while i < len(cs) and cs[i] != QUOTE:
        if cs[i] == BACKSLASH and i + 1 < len(cs):
            s += chr(cs[i])
            i += 1
        s += chr(cs[i])
        i += 1
    return (s^, i + 1)


def raw_string(cs: List[Int], var i: Int) -> Optional[Tuple[String, Int]]:
    """The text of a raw string whose `r` ends before `i`, at its `#`s or
    its quote, and the index after it; `None` if no raw string starts
    there."""
    var hashes = 0
    while i < len(cs) and cs[i] == HASH:
        hashes += 1
        i += 1
    if i >= len(cs) or cs[i] != QUOTE:
        return None
    var close = String('"', "#" * hashes)
    var start = i + 1
    var j = start
    while j < len(cs) and not at(cs, j, close):
        j += 1
    return (text_of(cs, start, j), j + 1 + hashes)


def tokens(src: StringSpan) -> List[Tok]:
    """The tokens of the Rust source `src`, without its comments."""
    var cs = chars(src)
    var out = List[Tok]()
    var i = 0
    while i < len(cs):
        var c = cs[i]
        if is_whitespace(c):
            i += 1
        elif at(cs, i, "//"):
            while i < len(cs) and cs[i] != LINE_FEED:
                i += 1
        elif at(cs, i, "/*"):
            var depth = 0
            while i < len(cs):
                if at(cs, i, "/*"):
                    depth += 1
                    i += 2
                elif at(cs, i, "*/"):
                    depth -= 1
                    i += 2
                    if depth == 0:
                        break
                else:
                    i += 1
        elif c == QUOTE:
            var (s, j) = string(cs, i + 1)
            out.append(Tok.str(s^))
            i = j
        elif c == APOSTROPHE:
            # A char literal, `'x'` or `'\n'`, or a lifetime, `'a`.
            if i + 1 < len(cs) and cs[i + 1] == BACKSLASH:
                # The quote, the backslash and the escaped character, then
                # the rest of a `\u{…}` or `\x…` escape.
                i += 3
                while i < len(cs) and cs[i] != APOSTROPHE:
                    i += 1
                i += 1
            elif i + 2 < len(cs) and cs[i + 2] == APOSTROPHE:
                i += 3
            else:
                i += 1
        elif is_alphabetic(c) or c == 95:
            var start = i
            while i < len(cs) and (is_alphanumeric(cs[i]) or cs[i] == 95):
                i += 1
            var word = text_of(cs, start, i)
            var raw: Optional[Tuple[String, Int]] = None
            if word == "r" or word == "br":
                raw = raw_string(cs, i)
            if raw:
                out.append(Tok.str(raw.value()[0]))
                i = raw.value()[1]
            elif word == "b" and i < len(cs) and cs[i] == QUOTE:
                var (s, j) = string(cs, i + 1)
                out.append(Tok.str(s^))
                i = j
            else:
                out.append(Tok.ident(word^))
        elif is_ascii_digit(c):
            while i < len(cs) and (is_alphanumeric(cs[i]) or cs[i] == 95):
                i += 1
        else:
            out.append(Tok.punct(chr(c)))
            i += 1
    return out^


def mojo_string(cs: List[Int], i: Int) -> Tuple[String, Int, Bool]:
    """The text of a Mojo string whose opening quote is at `i`, escapes as
    written, the index after its closing quote, and whether it is
    triple-quoted."""
    var q = chr(cs[i])
    var close = q
    if at(cs, i, q * 3):
        close = q * 3
    var n = close.byte_length()
    var j = i + n
    var s = String()
    while j < len(cs) and not at(cs, j, close):
        if cs[j] == BACKSLASH and j + 1 < len(cs):
            s += chr(cs[j])
            j += 1
        s += chr(cs[j])
        j += 1
    return (s^, j + n, n == 3)


def mojo_tokens(src: StringSpan) -> List[Tok]:
    """The tokens of the Mojo source `src`, without its comments. A
    triple-quoted string is documentation, as a Rust doc comment is, so it
    is left out too."""
    var cs = chars(src)
    var out = List[Tok]()
    var i = 0
    while i < len(cs):
        var c = cs[i]
        if is_whitespace(c):
            i += 1
        elif c == HASH:
            while i < len(cs) and cs[i] != LINE_FEED:
                i += 1
        elif c == QUOTE or c == APOSTROPHE:
            var (s, j, doc) = mojo_string(cs, i)
            if not doc:
                out.append(Tok.str(s^))
            i = j
        elif is_alphabetic(c) or c == 95:
            var start = i
            while i < len(cs) and (is_alphanumeric(cs[i]) or cs[i] == 95):
                i += 1
            var word = text_of(cs, start, i)
            var prefix = (
                word == "r" or word == "t" or word == "f" or word == "b"
            )
            if (
                prefix
                and i < len(cs)
                and (cs[i] == QUOTE or cs[i] == APOSTROPHE)
            ):
                var (s, j, doc) = mojo_string(cs, i)
                if not doc:
                    out.append(Tok.str(s^))
                i = j
            else:
                out.append(Tok.ident(word^))
        elif is_ascii_digit(c):
            while i < len(cs) and (is_alphanumeric(cs[i]) or cs[i] == 95):
                i += 1
        else:
            out.append(Tok.punct(chr(c)))
            i += 1
    return out^


def is_cfg_test(ts: List[Tok], i: Int) -> Bool:
    """Whether the tokens from `i` start with `#[cfg(test)]`."""
    return (
        punct_at(ts, i, "#")
        and punct_at(ts, i + 1, "[")
        and ident_at(ts, i + 2, "cfg")
        and punct_at(ts, i + 3, "(")
        and ident_at(ts, i + 4, "test")
        and punct_at(ts, i + 5, ")")
        and punct_at(ts, i + 6, "]")
    )


def code(ts: List[Tok]) -> List[Tok]:
    """The code of a source's tokens: each item marked `#[cfg(test)]` is
    cut, up to the `;` that ends it or the brace that closes its body,
    outside any bracket, as in `const X: [&str; 1] = ["br"];`."""
    var out = List[Tok]()
    var i = 0
    while i < len(ts):
        if not is_cfg_test(ts, i):
            out.append(ts[i].copy())
            i += 1
            continue
        i += 7
        var depth = 0
        while i < len(ts):
            ref t = ts[i]
            i += 1
            if is_punct(t, ";") and depth == 0:
                break
            elif opens(t):
                depth += 1
            elif closes(t):
                depth = max(depth - 1, 0)
                if depth == 0 and is_punct(t, "}"):
                    break
    return out^


def closing(ts: List[Tok], open: Int) -> Int:
    """The index of the bracket that closes the one at `open`, or the
    end."""
    var depth = 0
    for k in range(open, len(ts)):
        if opens(ts[k]):
            depth += 1
        elif closes(ts[k]):
            depth = max(depth - 1, 0)
            if depth == 0:
                return k
    return len(ts)


@fieldwise_init
struct TestMod(Copyable, Equatable, Movable, Writable):
    """A module that a source compiles only for its unit tests,
    `#[cfg(test)] mod name;` or `#[cfg(test)] mod name { … }`, and the
    file that its `#[path = "…"]` names, if it has one."""

    var name: String
    """The module's name."""
    var path: Optional[String]
    """The file that its `#[path]` names."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes the module as Rust's `{:?}` would."""
        writer.write("TestMod { name: ", self.name, ", path: ")
        if self.path:
            writer.write("Some(", self.path.value(), ")")
        else:
            writer.write("None")
        writer.write(" }")


def test_modules(ts: List[Tok]) -> List[TestMod]:
    """The test modules of a source's tokens, comments left out but the
    `#[cfg(test)]` items kept."""
    var out = List[TestMod]()
    var test = False
    var path: Optional[String] = None
    var i = 0
    while i < len(ts):
        if is_punct(ts[i], "#") and punct_at(ts, i + 1, "["):
            var end = closing(ts, i + 1)
            var lo = min(i + 2, end)
            test = test or is_cfg_test(ts, i)
            if (
                end - lo == 3
                and is_ident(ts[lo], "path")
                and is_punct(ts[lo + 1], "=")
                and str_of(ts[lo + 2])
            ):
                path = str_of(ts[lo + 2])
            i = end + 1
            continue
        if is_ident(ts[i], "pub"):
            i += 1
            if punct_at(ts, i, "("):
                i = closing(ts, i) + 1
            continue
        if is_ident(ts[i], "mod") and i + 1 < len(ts) and test:
            var name = ident_of(ts[i + 1])
            if name:
                out.append(TestMod(name.value(), path))
        test = False
        path = None
        i += 1
    return out^


def enum_variants(ts: List[Tok]) -> List[Tuple[String, List[String]]]:
    """Each `enum` of the Rust code and the names of its variants."""
    var out = List[Tuple[String, List[String]]]()
    for k in range(len(ts)):
        if not is_ident(ts[k], "enum") or k + 1 >= len(ts):
            continue
        var name = ident_of(ts[k + 1])
        if not name:
            continue
        var open = -1
        for j in range(k, len(ts)):
            if is_punct(ts[j], "{"):
                open = j
                break
        if open < 0:
            continue
        var depth = 0
        var expect = True
        var variants = List[String]()
        for j in range(open, len(ts)):
            ref t = ts[j]
            if opens(t):
                depth += 1
            elif closes(t):
                depth -= 1
                if depth == 0:
                    break
            elif is_punct(t, ",") and depth == 1:
                expect = True
            elif depth == 1 and expect and ident_of(t):
                variants.append(ident_of(t).value())
                expect = False
        out.append((name.value(), variants^))
    return out^


def ends_a_union(t: Tok) -> Bool:
    """Whether `t` starts what follows a union's cases: a method, another
    item, an import or a decorator."""
    var stops: List[String] = [
        "def",
        "fn",
        "struct",
        "__union",
        "trait",
        "comptime",
        "from",
        "import",
    ]
    var w = ident_of(t)
    return (Bool(w) and w.value() in stops) or is_punct(t, "@")


def union_cases(ts: List[Tok]) -> List[Tuple[String, List[String]]]:
    """Each `__union` of the Mojo code and the names of its cases, the
    Mojo form of a Rust `enum` with data."""
    var out = List[Tuple[String, List[String]]]()
    for k in range(len(ts)):
        if not is_ident(ts[k], "__union") or k + 1 >= len(ts):
            continue
        var name = ident_of(ts[k + 1])
        if not name:
            continue
        var cases = List[String]()
        var j = k + 2
        while j < len(ts) and not ends_a_union(ts[j]):
            if is_ident(ts[j], "case") and j + 1 < len(ts):
                var c = ident_of(ts[j + 1])
                if c:
                    cases.append(c.value())
            j += 1
        out.append((name.value(), cases^))
    return out^
