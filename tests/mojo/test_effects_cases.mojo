"""The effects of each op instance of the dialects in tree, the core and
`gpu` (ADR-2026-11-09-1541), on the shared cases of
`tests/dialects/effects.cases`, `effects-gpu.cases` and `effects-asm.cases`,
which `lean/KoanTest/EffectCases.lean` reads too, so the registry's sets are
`Core.Op.effects` and those of `gpu`. Each case pins the first op of the
entry block of `@f`, which takes
its operands from `@f`'s parameters. Each pinned op is control exactly
when it is a terminator, as Lean's `notControl` asks. The port of funk's
`crates/funk-ir/tests/effects.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects import gpu
from monk_ir.dialects.core import dialect as core
from monk_ir.dialects.core.arith import wrap_flag_sets
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.div import division_ops
from monk_ir.dialects.core.float_arith import float_arith_ops
from monk_ir.dialects.in_tree import in_tree
from monk_ir.effects import Effects
from monk_ir.ir.attr import WORD, Attr, Type
from monk_ir.ir.body import Op
from monk_ir.ir.module import Module
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import OpTypes
from monk_ir.text.parse import parse
from monk_ir.verify.module import verify

comptime CASES = "tests/dialects/effects.cases"
"""The shared cases of the core."""
comptime GPU_CASES = "tests/dialects/effects-gpu.cases"
"""The shared cases of `gpu`, read after the core's."""
comptime ASM_CASES = "tests/dialects/effects-asm.cases"
"""The shared cases of `asm`, read after `gpu`'s."""


@fieldwise_init
struct Case(Copyable, Movable):
    """One shared case: its name, the effects it pins and its text."""

    var name: String
    var effects: String
    var text: String


def cases() raises -> List[Case]:
    """The shared cases, in order: the core's, then `gpu`'s, then `asm`'s."""
    var out = read(CASES)
    out.extend(read(GPU_CASES))
    out.extend(read(ASM_CASES))
    return out^


def read(path: String) raises -> List[Case]:
    """The cases of one shared file, in order."""
    var all: String
    with open(path, "r") as f:
        all = f.read()
    var out = List[Case]()
    var pieces = all.split("=== ")
    for k in range(1, len(pieces)):
        var piece = pieces[k]
        var nl = piece.find("\n")
        assert_true(Bool(nl), "a case has a text")
        var head = piece[byte = : nl.value()]
        var sp = head.find(" ")
        assert_true(Bool(sp), "a case names its effects")
        out.append(
            Case(
                String(head[byte = : sp.value()]),
                String(head[byte = sp.value() + 1 :]),
                String(piece[byte = nl.value() + 1 :]),
            )
        )
    return out^


def pinned(m: Module) raises -> Tuple[Op, List[Type]]:
    """The pinned op of a case, with the types of its operands."""
    for item in m.items:
        match item:
            case .func(f):
                if f.name != "f":
                    continue
                var op = f.body.blocks[0].ops[0].copy()
                var operands = List[Type]()
                for x in op.operands:
                    var found = False
                    for p in f.params:
                        if p.name == x:
                            operands.append(p.ty.copy())
                            found = True
                            break
                    assert_true(found, "an operand is a parameter")
                return (op^, operands^)
            case _:
                pass
    raise Error("the case has @f")


def effects_of(reg: Registry, c: Case) raises -> Effects:
    """The effects of a case's pinned op, which must verify, decode and be
    control exactly when it is a terminator."""
    var m: Module
    try:
        m = parse(c.text, reg)
    except e:
        raise Error(String(c.name, ": ", e))
    var ds = verify(m, reg)
    var shown = String()
    for d in ds:
        shown += String(d, "\n")
    assert_equal(len(ds), 0, String(c.name, ": ", shown))
    var p = pinned(m)
    ref op = p[0]
    var results = List[Type]()
    for d in op.results:
        results.append(d.ty.copy())
    var types = OpTypes(op.attrs.copy(), p[1].copy(), results^)
    var effects = reg.effects(op.name, types)
    assert_true(Bool(effects), String(c.name, ": ", op.name, " is registered"))
    var spec = reg.op(op.name)
    assert_true(Bool(spec), "the op is registered")
    ref s = spec.value()
    var shape = s.decode(s.name, types)
    assert_equal(
        effects.value().control, shape.terminator, String(c.name, ": control")
    )
    return effects.value().copy()


def test_each_op_has_the_effects_of_its_lean_declaration() raises:
    var reg = in_tree()
    var cs = cases()
    assert_equal(len(cs), 124)
    for c in cs:
        assert_equal(String(effects_of(reg, c)), c.effects, c.name)


def words(attrs: List[Attr]) -> List[String]:
    """The words among `attrs`, in order."""
    var out = List[String]()
    for a in attrs:
        if a.kind() == WORD:
            out.append(a.text())
    return out^


def key(name: String, flags: List[String]) -> String:
    """An op and its flags as one string, for a set of them."""
    return String(name, ":", " ".join(flags))


def as_set(var keys: List[String]) -> List[String]:
    """`keys` sorted, each once: a `BTreeSet` as a list."""
    sort(keys)
    var out = List[String]()
    for k in keys:
        if len(out) == 0 or out[len(out) - 1] != k:
            out.append(k)
    return out^


def test_the_cases_pin_every_op_and_every_flag() raises:
    """The cases pin every core op, and every attribute that changes a set:
    each flag set of `add`, `sub` and `mul`, `exact` on `sdiv` and
    `udiv`, and `nnan` and `ninf` on each float op, with `nsz`, which
    keeps it pure, on two of them; and every op of `gpu`: a question's
    dimension changes no set, and `gpu.work_group_alloca` allocates in its
    result's memory."""
    var reg = in_tree()
    var gpu_ops = List[String]()
    for op in gpu.dialect().ops:
        gpu_ops.append(op.name)
    var got = List[String]()
    for c in cases():
        var p = pinned(parse(c.text, reg))
        ref op = p[0]
        var flags = words(op.attrs)
        if op.name == "icmp" or op.name == "fcmp":
            _ = flags.pop()
        # alloca's words are its kind and its type, gpu's a dimension or
        # the type of gpu.work_group_alloca, and load's, store's, memcpy's,
        # memmove's and memset's their ordering, which change no set: an
        # allocation allocates in its result's memory, load reads its
        # pointer's, store and a fill write it, and a copy or move does
        # both.
        var ordered: List[String] = [
            "alloca",
            "load",
            "store",
            "memcpy",
            "memmove",
            "memset",
        ]
        if op.name in ordered or op.name in gpu_ops:
            flags.clear()
        got.append(key(op.name, flags))
    var want = List[String]()
    for op in core.dialect().ops:
        want.append(key(op.name, List[String]()))
    for name in gpu_ops:
        want.append(key(name, List[String]()))
    var wrapping: List[String] = ["add", "sub", "mul"]
    for name in wrapping:
        for flags in wrap_flag_sets():
            want.append(key(name, flags))
    for d in division_ops():
        if d[1]:
            want.append(key(d[0], ["exact"]))
    var float_ops = List[String]()
    for spec in float_arith_ops():
        float_ops.append(spec.name)
    float_ops.append("fcmp")
    for name in float_ops:
        var fast: List[String] = ["nnan", "ninf"]
        for flag in fast:
            want.append(key(name, [flag]))
    var nsz: List[String] = ["fadd", "fneg"]
    for name in nsz:
        want.append(key(name, ["nsz"]))
    assert_equal(
        String("\n").join(as_set(got^)), String("\n").join(as_set(want^))
    )


def test_an_unregistered_op_has_no_effects() raises:
    var types = OpTypes(List[Attr](), List[Type](), List[Type]())
    assert_true(not core_registry().effects("toy.make", types))
    assert_true(not Registry().effects("ret", types))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
