"""The words and the rules of G0's source check (`test_g0.mojo`): the
helpers of funk's `crates/funk-ir/tests/g0.rs`, kept apart from its tests
for the size of the files. They read Rust as funk's do, and Mojo beside it:
see `test_g0.mojo`."""

from std.os import getenv

from g0_scan import (
    Tok,
    code,
    enum_variants,
    ident_at,
    ident_of,
    is_ident,
    mojo_tokens,
    punct_at,
    str_of,
    tokens,
    union_cases,
)
from monk_ir.dialects import gpu
from monk_ir.dialects.core import dialect as core
from monk_ir.dialects.core.access import orderings
from monk_ir.dialects.core.alloca import alloc_kinds
from monk_ir.dialects.core.arith import wrap_flag_sets
from monk_ir.dialects.core.compare import float_predicates, predicates
from monk_ir.dialects.core.fast_math import fast_math_flags
from monk_ir.dialects.core.rounding import rounding_modes
from monk_ir.dialects.core.types import float_aliases
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.registry.errors import rust_debug


def core_ops() -> List[String]:
    """The core dialect's op names, from its registration."""
    var out = List[String]()
    for op in core.dialect().ops:
        out.append(op.name)
    return out^


def core_words() -> List[String]:
    """Every word of the core dialect's text, but the `iN` types, which
    `is_core_word` matches by their form."""
    var words = core_ops()
    words.extend(predicates())
    words.extend(float_predicates())
    words.extend(fast_math_flags())
    words.extend(orderings())
    words.extend(rounding_modes())
    words.extend(alloc_kinds())
    for a in float_aliases():
        words.append(a[0])
    for s in wrap_flag_sets():
        words.extend(s.copy())
    # `sdiv exact`, the `i1` constants, the pointer type `ptr`, the head of
    # a float format without a name, `float`, and the head of a rounding
    # mode, `round`, which the dialect does not export by name.
    var more: List[String] = ["exact", "true", "false", "ptr", "float", "round"]
    words.extend(more^)
    sort(words)
    var out = List[String]()
    for w in words:
        if len(out) == 0 or out[len(out) - 1] != w:
            out.append(w)
    return out^


def is_core_word(words: List[String], s: StringSpan) -> Bool:
    """Whether `s` is a word of the core dialect's text: one of `words`, or
    a type `iN`."""
    var int = False
    if s.startswith("i") and s.byte_length() > 1:
        int = True
        for cp in s[byte=1:].codepoints():
            var n = cp.to_u32()
            if n < 48 or n > 57:
                int = False
    return int or String(s) in words


def camel(word: String) -> String:
    """The variant name that an `enum` of core ops would give `word`:
    `cond_br` gives `CondBr`."""
    var out = String()
    for part in word.split("_"):
        var first = True
        for cp in part.codepoints():
            if first:
                out += String(cp).upper()
                first = False
            else:
                out += String(cp)
    return out^


def g0_root() -> String:
    """The tree whose `src/` the check reads."""
    return getenv("MONK_G0_ROOT", ".")


def source_code(path: String, src: String) -> List[Tok]:
    """The code of the source at `path`: a Mojo or a Rust one."""
    if path.endswith(".mojo"):
        return mojo_tokens(src)
    return code(tokens(src))


def names_the_dialects_module(ts: List[Tok]) -> Bool:
    """Whether the Rust code names the `dialects` module: as a part of a
    path, as in `crate::dialects::core` or `use crate::{dialects, ir}`, or
    in its declaration. A field, a variable or a parameter of that name is
    not the module."""
    var in_use = False
    for k in range(len(ts)):
        if is_ident(ts[k], "use"):
            in_use = not punct_at(ts, k + 1, "<")
        elif punct_at(ts, k, ";"):
            in_use = False
        elif is_ident(ts[k], "dialects"):
            var after_mod = ident_at(ts, k - 1, "mod")
            var colons_after = punct_at(ts, k + 1, ":") and punct_at(
                ts, k + 2, ":"
            )
            var colons_before = punct_at(ts, k - 2, ":") and punct_at(
                ts, k - 1, ":"
            )
            if in_use or after_mod or colons_after or colons_before:
                return True
    return False


def imports_dialects(ts: List[Tok], var j: Int) -> Bool:
    """Whether the names that a `from … import` lists from `j` on hold
    `dialects`: in parentheses, or separated by commas, each perhaps with
    `as` and its own name."""
    if punct_at(ts, j, "("):
        while j < len(ts) and not punct_at(ts, j, ")"):
            if is_ident(ts[j], "dialects"):
                return True
            j += 1
        return False
    while j < len(ts):
        if not ident_of(ts[j]):
            return False
        if is_ident(ts[j], "dialects"):
            return True
        j += 1
        if ident_at(ts, j, "as"):
            j += 2
        if not punct_at(ts, j, ","):
            return False
        j += 1
    return False


def names_the_dialects_package(ts: List[Tok]) -> Bool:
    """Whether the Mojo code names the package `monk_ir.dialects`: in a
    path, as in `from monk_ir.dialects.core import …` or
    `import monk_ir.dialects`, as a relative `from ..dialects import …`,
    or among the names of `from monk_ir import …` or `from . import …`. A
    field, a variable or a parameter of that name is not the package."""
    for k in range(len(ts)):
        if is_ident(ts[k], "dialects"):
            if punct_at(ts, k - 1, ".") and ident_at(ts, k - 2, "monk_ir"):
                return True
            var j = k - 1
            while punct_at(ts, j, "."):
                j -= 1
            if j < k - 1 and ident_at(ts, j, "from"):
                return True
        if is_ident(ts[k], "from"):
            var j = k + 1
            var dots = 0
            while punct_at(ts, j, "."):
                dots += 1
                j += 1
            var from_root = dots > 0 and ident_at(ts, j, "import")
            if ident_at(ts, j, "monk_ir") and ident_at(ts, j + 1, "import"):
                from_root = True
                j += 1
            if from_root and imports_dialects(ts, j + 1):
                return True
    return False


def names_the_dialects(path: String, ts: List[Tok]) -> Bool:
    """Whether the code of the source at `path` names the dialects."""
    if path.endswith(".mojo"):
        return names_the_dialects_package(ts)
    return names_the_dialects_module(ts)


def debug_list(xs: List[String]) -> String:
    """`xs` as Rust's `{:?}` writes a list of strings."""
    var out = String("[")
    for k in range(len(xs)):
        if k > 0:
            out += ", "
        out += rust_debug(xs[k])
    return out + "]"


def enums_of_core_ops(ts: List[Tok], variants: List[String]) -> List[String]:
    """Each `enum` of the Rust code with two or more variants named after
    core ops: a closed set of ops. One such variant is not one: the spec's
    own `Exit` has a variant `ret`."""
    var out = List[String]()
    for e in enum_variants(ts):
        var ops = List[String]()
        for v in e[1]:
            if v in variants:
                ops.append(v)
        if len(ops) >= 2:
            out.append(String(e[0], " { ", debug_list(ops), " }"))
    return out^


def unions_of_core_ops(ts: List[Tok], ops: List[String]) -> List[String]:
    """Each union of the Mojo code with two or more cases named after core
    ops, as written or with the `_` that a keyword takes after it."""
    var out = List[String]()
    for u in union_cases(ts):
        var named = List[String]()
        for c in u[1]:
            if String(c.removesuffix("_")) in ops:
                named.append(c)
        if len(named) >= 2:
            out.append(String(u[0], " { ", debug_list(named), " }"))
    return out^


def bare_op_text(name: String) -> String:
    """The text of a module with one function, `@f`, whose entry block
    holds one op, `name`, with no parts."""
    return String(
        "func @f() {\n^entry:\n  ",
        name,
        " @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )


def bare_op_module(name: String) -> Module:
    """That module, built."""
    var m = Module()
    var here = m.locs.push(Location.unknown())
    return m^.func(Func("f").block(Block("entry").op(Op(name, here))))


def strings_written(ts: List[Tok]) -> List[String]:
    """The strings of the code `ts`, each written alone."""
    var out = List[String]()
    for t in ts:
        var s = str_of(t)
        if s:
            out.append(s.value())
    return out^


def shared_words() -> List[String]:
    """The core's words that generic code writes too: `global` and
    `const`, a global's item kind and flag (the human's ruling of
    2026-11-20, pmatos/funk#237 Q4). Both are words of `core_words`:
    `const` an op and `global` a kind of `alloca`. `scripts/check_g0.py`
    leaves out `align` as well, which `core_words` does not hold."""
    return ["global", "const"]


def core_words_written(words: List[String], ts: List[Tok]) -> List[String]:
    """The strings of the code `ts` that are words of the core dialect,
    each written alone, but the shared words."""
    var out = List[String]()
    for s in strings_written(ts):
        if is_core_word(words, s) and s not in shared_words():
            out.append(s)
    return out^


def gpu_words() -> List[String]:
    """Every word of the gpu dialect's text: its ops, from its registration,
    and its dimensions."""
    var words = List[String]()
    for op in gpu.dialect().ops:
        words.append(op.name)
    words.extend(gpu.dimensions())
    return words^


def gpu_words_written(words: List[String], ts: List[Tok]) -> List[String]:
    """The strings of the code `ts` that are words of the gpu dialect."""
    var out = List[String]()
    for s in strings_written(ts):
        if s in words:
            out.append(s)
    return out^
