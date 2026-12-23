"""Reading the core dialect's ops, their attributes and their text out of
its Lean sources, for the tests that check the coverage matrix's cells
follow them."""

import functools
import re
from pathlib import Path

import cells

CORE = Path(__file__).resolve().parents[2] / "lean" / "Koan" / "Core"
TEXT = CORE / "Text.lean"
FLOAT_OP_TEXT = CORE / "FloatOpText.lean"
ROUNDING_TEXT = CORE / "RoundingText.lean"
VALIDATION = CORE / "Validation.lean"
OP_ATTRS = CORE / "OpAttrs.lean"
MEM_COPY_TEXT = CORE / "MemCopyText.lean"


def definition(text: str, name: str) -> str:
    """The lines of the Lean definition `name`, up to the next blank line."""
    start = text.index(f"def {name} ")
    end = text.index("\n\n", start)
    return text[start:end]


def attr_lists(body: str) -> set[str]:
    """The attribute lists that a decoder of `Text.lean` accepts, each as
    its words joined by spaces."""
    found = set()
    for words, result in re.findall(r"\| \[([^\]]*)\] => (\w+)", body):
        if result == "some":
            found.add(" ".join(re.findall(r'\.word "(\w+)"', words)))
    return found


@functools.cache
def round_attrs() -> tuple[str, ...]:
    """The rounding attributes that are cells, as the text writes them:
    `roundAttr` of each mode that `Op.Valid` accepts, every other mode
    decoding and failing validation."""
    rounding = ROUNDING_TEXT.read_text(encoding="utf-8")
    head = re.findall(r'\.app "(\w+)"', definition(rounding, "roundAttr"))
    valid = definition(VALIDATION.read_text(encoding="utf-8"), "Op.Valid")
    modes = sorted(set(re.findall(r"\br = \.(\w+)", valid)))
    word = definition(rounding, "RoundingMode.word")
    return tuple(
        f"{h}({w})"
        for h in head
        for m in modes
        for w in re.findall(rf'\| \.{m} => "(\w+)"', word)
    )


def op_attrs(floats: str, kind: str) -> dict[str, tuple[str, ...]]:
    """The attributes that each float op of `kind`, `FBin` or `FUnary`,
    reads by its name in `read`: a mode, of which `round(rne)` is a cell,
    or none."""
    body = definition(floats, f"{kind}.read")
    found = {}
    for name, result in re.findall(r'\n  \| "(\w+)", as => (.*)', body):
        found[name] = round_attrs() if "decodeRound" in result else ("",)
    return found


def decoded_attrs(text: str, floats: str) -> dict[str, tuple[str, ...]]:
    """The attributes that are cells of each op, as `Op.decode` reads
    them: the arm of an op that reads its attributes with `decodeWrap`,
    `decodeExact` or `Pred.all` takes theirs, `fcmp` the predicates of
    `FPred.all` through `decodeFcmp`, a float op of arithmetic
    takes `round(rne)` or none, as `decodeFma`, `FBin.read` and
    `FUnary.read` read them, a conversion from an integer `round(rne)`,
    as `decodeIntToFloat` reads it, `fptrunc` `round(rne)` and `fpext`
    none, as `decodeFptrunc` and `decodeFpext` read them, a conversion to
    an integer none, as `decodeFloatToInt` reads it, and an op of
    `plainBinOps`, or whose arm takes them through `bare`, as
    `decodePtrAdd` does, takes none. A constant's value, a callee and
    what `alloca` reads with `decodeAlloca`, its kind, type, count and
    alignment, are not cells: an allocation's cell is the width of its
    type. Nor are `load`'s and `store`'s ordering and alignment, which
    `decodeLoad` and `decodeStore` read: a load's cell is the width of its
    result, and a store's the width of its value. Nor are the layout and
    field that `decodeFieldAddr` reads for `fieldaddr`: its cell is the
    width of its index. Nor is the symbol that `decodeGlobalAddr` and
    `decodeFuncAddr` read: each address is one cell. Nor are the target,
    template, constraints, clobbers and effects that `AsmBlock.read` reads
    for `asm`: it is one cell. Nor is the signature that `decodeIndirectCall`
    reads: an indirect call's cells are its results, as a direct call's
    are; a tail call is one cell. Nor is the ordering that `decodeMemCopy` and
    `decodeMemSet` read: a copy's, a move's and a fill's cell is the width
    of its length. `decodePtrExpose` and `decodePtrFromInt` read no
    attributes. Any other arm is not known."""
    body = definition(text, "Op.decode")
    arms = dict(re.findall(r'\n  \| "(\w+)" =>(.*?)(?=\n  \| |\Z)', body, re.DOTALL))
    for name in re.findall(r'\("(\w+)", \.\w+\)', definition(text, "plainBinOps")):
        arms.setdefault(name, "bare")
    readers = {
        "decodeWrap": cells.WRAP,
        "decodeExact": cells.EXACT,
        "Pred.all": cells.PREDS,
        "FPred.all": cells.FPREDS,
        "decodeFcmp": cells.FPREDS,
        "bare": ("",),
        "decodeCast": ("",),
        "decodeFma": round_attrs(),
        "decodeBitcast": ("",),
        "decodeIntToFloat": round_attrs(),
        "decodeFpext": ("",),
        "decodeFptrunc": round_attrs(),
        "decodeFloatToInt": ("",),
        "decodePtrAdd": ("",),
        "decodeAlloca": ("",),
        "decodeLoad": ("",),
        "decodeStore": ("",),
        "decodeMemCopy": ("",),
        "decodeMemSet": ("",),
        "decodeFieldAddr": ("",),
        "decodePtrExpose": ("",),
        "decodePtrFromInt": ("",),
        "decodeGlobalAddr": ("",),
        "decodeFuncAddr": ("",),
        "AsmBlock.read": ("",),
    }
    by_ctor = {
        "decodeFBin": op_attrs(floats, "FBin"),
        "decodeFUnary": op_attrs(floats, "FUnary"),
    }
    found = {}
    for name, arm in arms.items():
        if name in ("const", "call", "call_indirect", *cells.TAIL_OPS):
            found[name] = ("",)
            continue
        if ctor := re.search(r'(decodeFBin|decodeFUnary) "(\w+)"', arm):
            found[name] = by_ctor[ctor.group(1)].get(ctor.group(2), ("unknown",))
            continue
        read = [
            attrs
            for reader, attrs in readers.items()
            if re.search(rf"\b{re.escape(reader)}", arm)
        ]
        found[name] = read[0] if len(read) == 1 else ("unknown",)
    return found


def fast_math(floats: str, ops: str) -> tuple[tuple[str, ...], tuple[str, ...]]:
    """The words of the fast-math flags in the order `FastMath.attrs` writes
    them, and those that `FastMath.Reserved` names, which validation
    rejects."""
    words = re.findall(r'\.word "(\w+)"', definition(floats, "FastMath.attrs"))
    reserved = re.findall(r"fl\.(\w+)", definition(ops, "FastMath.Reserved"))
    return tuple(words), tuple(reserved)


def flagged_ops(text: str) -> dict[str, set[str]]:
    """The constructors that each arm of `Op.attrs` gives attributes, by
    what the arm writes: the wrap flags, `exact`, a predicate's name, a
    constant or a callee."""
    found: dict[str, set[str]] = {}
    arms = re.findall(r"\n  \| ([._][^=]*)=> (.*)", definition(text, "Op.attrs"))
    for ctors, result in arms:
        found.setdefault(result.strip(), set()).update(re.findall(r"\.(\w+)", ctors))
    return found
