"""G0's check on monk's side (ADR-2026-11-03-0600): the port of funk's
`crates/funk-ir/tests/g0.rs`.

`monk_ir` holds an op as data, a name and its parts, and learns what an op
means only from the `Registry`: there is no closed set of ops, and the IR,
the parser, the printer and the verifier have no per-op code
(ADR-2026-10-29-2016, ADR-2026-10-30-1146). The tests check it two ways. An
empty registry knows no op, so nothing outside the registry knows one. And
the code of every module but the dialects and the module generator writes
no word of the core dialect's text but the words a global's text shares
with it, names the dialects' package only in the package's root and the
registry, and declares no union with two or more cases named after core
ops. It writes no word of the second dialect in tree, `gpu`, either
(ADR-2026-11-09-1545).

funk reads its Rust sources; monk's are Mojo, in `src/monk_ir`, read from
the tree at `MONK_G0_ROOT`, or at the current directory, monk's root, when
that is not set. A Mojo source is read by `g0_scan.mojo_tokens`: a `#`
comment and a triple-quoted docstring are not code, as a Rust comment and
doc comment are not. A Mojo union is a Rust `enum` with data, and its cases
are written as the ops are. Each test of a Rust snippet keeps funk's
snippets, and checks the same on their Mojo forms."""

from std.testing import assert_equal, assert_true, TestSuite

from g0_check import (
    bare_op_module,
    bare_op_text,
    camel,
    core_ops,
    core_words,
    core_words_written,
    enums_of_core_ops,
    g0_root,
    gpu_words,
    gpu_words_written,
    is_core_word,
    names_the_dialects,
    names_the_dialects_module,
    names_the_dialects_package,
    shared_words,
    source_code,
    unions_of_core_ops,
)
from g0_scan import code, mojo_tokens, tokens
from g0_sources import generic_sources
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Def, Op, Succ
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.registry.registry import Registry
from monk_ir.text.errors import ParseError
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify


def messages(m: Module, reg: Registry) -> List[String]:
    """The messages of the diagnostics of `m`."""
    var out = List[String]()
    for d in verify(m, reg):
        out.append(d.message)
    return out^


def parse_error(text: String, reg: Registry) -> Optional[ParseError]:
    """The parse error of `text`, or `None` if it parses."""
    try:
        _ = parse(text, reg)
    except e:
        return e^
    return None


def core_written(src: String) -> List[String]:
    """The core words that the Rust source `src` writes alone."""
    return core_words_written(core_words(), code(tokens(src)))


def mojo_core_written(src: String) -> List[String]:
    """The core words that the Mojo source `src` writes alone."""
    return core_words_written(core_words(), mojo_tokens(src))


def test_an_op_is_a_name_and_its_parts() raises:
    # Built field by field, so this stops compiling if the name becomes
    # anything but a string or an op gains a part the spec does not have.
    var op = Op(
        results=List[Def](),
        name=String("gpu.launch"),
        attrs=List[Attr](),
        operands=List[String](),
        succs=List[Succ](),
        regions=List[Int](),
        loc=LocRef(0),
    )
    var m = Module()
    _ = m.locs.push(Location.unknown())
    m = m^.func(Func("f").block(Block("entry").op(op^)))
    assert_equal(print_module(m), bare_op_text("gpu.launch"))
    var want: List[String] = [
        "op gpu.launch is not registered",
        "the function writes a word of the dialect gpu, which the module's"
        + " dialect set does not name",
    ]
    assert_equal(messages(m, core_registry()), want)


def test_an_empty_registry_knows_no_op() raises:
    var none = Registry()
    for name in core_ops():
        var text = bare_op_text(name)
        var e = parse_error(text, none)
        assert_true(Bool(e), "no op parses without its dialect")
        assert_equal(e.value().reason, String("unknown op ", name), text)
        var m = bare_op_module(name)
        assert_equal(print_module(m), text)
        var want: List[String] = [String("op ", name, " is not registered")]
        assert_equal(messages(m, none), want)


def test_the_check_covers_the_ir_the_parser_the_printer_and_the_verifier() raises:
    var files = List[String]()
    for s in generic_sources(g0_root()):
        files.append(s[0])
    var wants: List[String] = [
        "src/monk_ir/__init__.mojo",
        "src/monk_ir/registry/registry.mojo",
        "src/monk_ir/ir/module.mojo",
        "src/monk_ir/text/grammar.mojo",
        "src/monk_ir/text/decode.mojo",
        "src/monk_ir/text/printer.mojo",
        "src/monk_ir/verify/ops.mojo",
    ]
    for want in wants:
        assert_true(want in files, String(want, " is not checked"))
    for f in files:
        assert_true(not f.startswith("src/monk_ir/dialects/"), f)
    assert_true(len(core_ops()) >= 25, String(len(core_ops())))
    var words = core_words()
    var some: List[String] = [
        "add",
        "cond_br",
        "poison",
        "slt",
        "nsw",
        "exact",
        "true",
        "ptr",
        "stack",
        "heap",
    ]
    for w in some:
        assert_true(is_core_word(words, w), w)
    assert_true(is_core_word(words, "i32") and not is_core_word(words, "i"))


def test_the_generic_modules_write_no_word_of_the_core_dialect() raises:
    var words = core_words()
    var found = String()
    for s in generic_sources(g0_root()):
        for w in core_words_written(words, source_code(s[0], s[1])):
            found += String(s[0], ': "', w, '"\n')
    assert_equal(
        found,
        "",
        "per-op code outside a dialect (ADR-2026-11-03-0600)",
    )


def test_a_gpu_word_written_alone_is_found_and_a_message_that_holds_one_is_not() raises:
    var words = gpu_words()
    assert_true("gpu.work_item_id" in words)
    assert_true("gpu.x" in words)
    var want: List[String] = ["gpu.work_item_id", "gpu.x"]
    assert_equal(
        gpu_words_written(
            words,
            code(
                tokens(
                    'fn f(n: &str) -> bool { n == "gpu.work_item_id" || n =='
                    ' "gpu.x" }'
                )
            ),
        ),
        want,
    )
    assert_equal(
        len(
            gpu_words_written(
                words,
                code(
                    tokens('fn why() -> &\'static str { "a gpu.x dimension" }')
                ),
            )
        ),
        0,
    )
    # The same, written in Mojo.
    assert_equal(
        gpu_words_written(
            words,
            mojo_tokens(
                "def f(n: String) -> Bool:\n    return n =="
                " \"gpu.work_item_id\" or n == 'gpu.x'\n"
            ),
        ),
        want,
    )
    var why = (
        'def why() -> String:\n    """Says "gpu.x"."""\n    return "a gpu.x'
        ' dimension"\n'
    )
    assert_equal(len(gpu_words_written(words, mojo_tokens(why))), 0)


def test_the_generic_modules_write_no_word_of_the_gpu_dialect() raises:
    var words = gpu_words()
    var found = String()
    for s in generic_sources(g0_root()):
        for w in gpu_words_written(words, source_code(s[0], s[1])):
            found += String(s[0], ': "', w, '"\n')
    assert_equal(
        found,
        "",
        "per-op code of gpu outside a dialect (ADR-2026-11-03-0600)",
    )


def test_a_word_that_names_a_core_op_and_a_generic_term_is_a_core_word() raises:
    """`poison` names a core op and S1's deferred-UB value. It is a word of
    the core dialect all the same: generic code does not write it alone as a
    string, and may write a message or a sentence that holds it, which is
    not a word (ADR-2026-11-03-0600)."""
    assert_true("poison" in core_ops())
    var poison: List[String] = ["poison"]
    var both: List[String] = ["poison", "freeze"]
    assert_equal(
        core_written('fn kind() -> &\'static str { "poison" }'), poison
    )
    assert_equal(
        core_written(
            'fn f(n: &str) -> bool { n == "poison" || n == "freeze" }'
        ),
        both,
    )
    var srcs: List[String] = [
        'fn why() -> String { format!("a poison divisor") }',
        'fn why() -> &\'static str { "poison: deferred UB" }',
        '// "poison" in a comment\nfn f() {}',
        '#[cfg(test)] mod t { fn f() { let _ = "poison"; } }',
    ]
    for src in srcs:
        assert_equal(len(core_written(src)), 0, src)
    # The same, written in Mojo.
    assert_equal(
        mojo_core_written('def kind() -> String:\n    return "poison"\n'),
        poison,
    )
    assert_equal(
        mojo_core_written(
            'def f(n: String) -> Bool:\n    return n == "poison" or n =='
            ' "freeze"\n'
        ),
        both,
    )
    var mojo_srcs: List[String] = [
        'def why() -> String:\n    return String("a poison divisor")\n',
        'def why() -> String:\n    return "poison: deferred UB"\n',
        '# "poison" in a comment\ndef f():\n    pass\n',
        'def f():\n    """The op "poison"."""\n    pass\n',
    ]
    for src in mojo_srcs:
        assert_equal(len(mojo_core_written(src)), 0, src)


def test_the_shared_words_are_not_found_and_another_core_op_is() raises:
    """`const` names a core op and `global` an `alloca` kind, and generic
    code writes them alone as a global's flag and kind (pmatos/funk#237
    Q4): both stay core words, the scan passes them, and `poison` beside
    them is found all the same."""
    var words = core_words()
    assert_true("const" in core_ops())
    for w in shared_words():
        assert_true(is_core_word(words, w), w)
    var poison: List[String] = ["poison"]
    assert_equal(
        core_written(
            'fn f() -> [&\'static str; 3] { ["global", "const", "poison"] }'
        ),
        poison,
    )
    # The same, written in Mojo.
    assert_equal(
        mojo_core_written(
            'def f() -> List[String]:\n    return ["global", "const",'
            ' "poison"]\n'
        ),
        poison,
    )


def test_an_alloca_kind_written_alone_is_a_core_word() raises:
    """The kinds of an `alloca` are words of the core dialect, as on the
    Lean side (`scripts/check_g0.py`): generic code does not write `stack`
    or `heap` alone, and may write a message that holds one."""
    var stack: List[String] = ["stack"]
    var heap: List[String] = ["heap"]
    assert_equal(core_written('fn kind() -> &\'static str { "stack" }'), stack)
    assert_equal(core_written('fn f(k: &str) -> bool { k == "heap" }'), heap)
    var srcs: List[String] = [
        'fn why() -> &\'static str { "a stack slot" }',
        '// "stack" in a comment\nfn f() {}',
        '#[cfg(test)] mod t { fn f() { let _ = "heap"; } }',
    ]
    for src in srcs:
        assert_equal(len(core_written(src)), 0, src)
    # The same, written in Mojo.
    assert_equal(
        mojo_core_written('def kind() -> String:\n    return "stack"\n'), stack
    )
    assert_equal(
        mojo_core_written(
            'def f(k: String) -> Bool:\n    return k == "heap"\n'
        ),
        heap,
    )
    var mojo_srcs: List[String] = [
        'def why() -> String:\n    return "a stack slot"\n',
        '# "stack" in a comment\ndef f():\n    pass\n',
        'def f():\n    """The kind "heap"."""\n    pass\n',
    ]
    for src in mojo_srcs:
        assert_equal(len(mojo_core_written(src)), 0, src)


def test_a_float_type_word_written_alone_is_a_core_word() raises:
    """The float types are words of the core dialect, as on the Lean side,
    which takes them from `TypeText.lean`: generic code does not write an
    alias such as `f32`, or the head `float` of a format without one,
    alone, and may write a message that holds one."""
    var words = core_words()
    var floats: List[String] = ["f16", "bf16", "f32", "f64", "f128", "float"]
    for w in floats:
        assert_true(is_core_word(words, w), w)
    var two: List[String] = ["f32", "float"]
    assert_equal(
        core_written('fn f(t: &str) -> bool { t == "f32" || t == "float" }'),
        two,
    )
    var srcs: List[String] = [
        'fn why() -> &\'static str { "an f32 operand" }',
        '// "bf16" in a comment\nfn f() {}',
        '#[cfg(test)] mod t { fn f() { let _ = "f64"; } }',
    ]
    for src in srcs:
        assert_equal(len(core_written(src)), 0, src)
    # The same, written in Mojo.
    assert_equal(
        mojo_core_written(
            'def f(t: String) -> Bool:\n    return t == "f32" or t == "float"\n'
        ),
        two,
    )
    var mojo_srcs: List[String] = [
        'def why() -> String:\n    return "an f32 operand"\n',
        '# "bf16" in a comment\ndef f():\n    pass\n',
        'def f():\n    """The type "f64"."""\n    pass\n',
    ]
    for src in mojo_srcs:
        assert_equal(len(mojo_core_written(src)), 0, src)


def test_only_the_registry_names_the_core_dialect() raises:
    var skip: List[String] = [
        "src/lib.rs",
        "src/registry.rs",
        "src/monk_ir/__init__.mojo",
        "src/monk_ir/registry/registry.mojo",
    ]
    var found = List[String]()
    for s in generic_sources(g0_root()):
        if s[0] in skip:
            continue
        if names_the_dialects(s[0], source_code(s[0], s[1])):
            found.append(s[0])
    assert_equal(
        len(found),
        0,
        String(
            "only the package's root declares the dialects and only the",
            " registry registers the core dialect (ADR-2026-11-03-0600): ",
            ", ".join(found),
        ),
    )


def test_the_dialects_module_is_named_only_as_a_path() raises:
    var named: List[String] = [
        "use crate::dialects;",
        "use crate::dialects::core::dialect;",
        "use crate::{dialects, ir};",
        "fn f() { super::dialects::core::dialect(); }",
        "fn f() { dialects::core::dialect(); }",
        "pub mod dialects;",
    ]
    for src in named:
        assert_true(names_the_dialects_module(code(tokens(src))), src)
    var not_named: List[String] = [
        "pub fn count(dialects: &[String]) -> usize { dialects.len() }",
        "fn f(&self) -> usize { self.dialects.len() }",
        "struct R { dialects: Vec<String> }",
        "fn f(d: Vec<String>) -> R { R { dialects: d } }",
        "fn f(dialects: &[u8]) -> impl Iterator + use<'_> { dialects.iter() }",
    ]
    for src in not_named:
        assert_true(not names_the_dialects_module(code(tokens(src))), src)
    # The same, written in Mojo.
    var mojo_named: List[String] = [
        "from monk_ir.dialects import gpu\n",
        "from monk_ir.dialects.core.dialect import core_registry\n",
        "import monk_ir.dialects\n",
        "from monk_ir import dialects, ir\n",
        "from monk_ir import (\n    ir,\n    dialects,\n)\n",
        "from ..dialects import in_tree\n",
        "def f():\n    _ = monk_ir.dialects.core.dialect.dialect()\n",
    ]
    for src in mojo_named:
        assert_true(names_the_dialects_package(mojo_tokens(src)), src)
    var mojo_not_named: List[String] = [
        "def count(dialects: List[String]) -> Int:\n    return len(dialects)\n",
        "def f(self) -> Int:\n    return len(self.dialects)\n",
        "struct R:\n    var dialects: List[String]\n",
        "def f(var d: List[String]) -> R:\n    return R(dialects=d^)\n",
        "from monk_ir import ir\n\nvar dialects = 1\n",
    ]
    for src in mojo_not_named:
        assert_true(not names_the_dialects_package(mojo_tokens(src)), src)


def test_no_enum_is_a_closed_set_of_core_ops() raises:
    var ops = core_ops()
    var variants = List[String]()
    for w in ops:
        variants.append(camel(w))
    var found = List[String]()
    for s in generic_sources(g0_root()):
        var ts = source_code(s[0], s[1])
        var closed: List[String]
        if s[0].endswith(".mojo"):
            closed = unions_of_core_ops(ts, ops)
        else:
            closed = enums_of_core_ops(ts, variants)
        for e in closed:
            found.append(String(s[0], ": ", e))
    assert_equal(
        len(found),
        0,
        String(
            "a closed enum of core ops outside a dialect",
            " (ADR-2026-11-03-0600): ",
            ", ".join(found),
        ),
    )
    assert_equal(camel("cond_br"), "CondBr")
    var one: List[String] = ['OpKind { ["Add", "Sub"] }']
    assert_equal(
        enums_of_core_ops(code(tokens("enum OpKind { Add, Sub }")), variants),
        one,
    )
    assert_equal(
        len(
            enums_of_core_ops(
                code(tokens("enum T { Br, CondBr(u8), Ret { n: u8 } }")),
                variants,
            )
        ),
        1,
    )
    assert_equal(
        len(
            enums_of_core_ops(code(tokens("enum Exit { Ret, Jump }")), variants)
        ),
        0,
    )
    assert_equal(
        len(
            enums_of_core_ops(
                code(
                    tokens(
                        "enum Tok { Str(String), Ident(String), Punct(char) }"
                    )
                ),
                variants,
            )
        ),
        0,
    )
    # The same, written in Mojo.
    var mojo_one: List[String] = ['OpKind { ["add", "sub"] }']
    assert_equal(
        unions_of_core_ops(
            mojo_tokens(
                "__union OpKind(Copyable):\n    case add()\n    case sub()\n"
            ),
            ops,
        ),
        mojo_one,
    )
    var t = (
        "__union T:\n    case br()\n    case cond_br(UInt8)\n    case ret_()\n"
    )
    assert_equal(len(unions_of_core_ops(mojo_tokens(t), ops)), 1)
    var exit = (
        "__union Exit:\n    case ret()\n    case jump()\n\n\ndef f(e: Exit):\n "
        "   match e:\n        case .ret():\n            pass\n        case _:\n"
        "            pass\n"
    )
    assert_equal(len(unions_of_core_ops(mojo_tokens(exit), ops)), 0)
    var tok = (
        "__union Tok:\n    case str(String)\n    case ident(String)\n    case"
        " punct(String)\n"
    )
    assert_equal(len(unions_of_core_ops(mojo_tokens(tok), ops)), 0)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
