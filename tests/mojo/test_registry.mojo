"""The registry routes each op and type by the dialect that its word names
(ADR-2026-11-09-1543): `name.word` belongs to the dialect `name`, and a
bare word to the core. Registration checks that a dialect writes its ops
under its own name and that the dialects it depends on are registered. The
port of funk's `crates/funk-ir/tests/registry.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core import dialect as core
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.effects import Effects
from monk_ir.ir.attr import Attr, Type
from monk_ir.registry.errors import RegistryError
from monk_ir.registry.registry import Dialect, Registry
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes, TypeCheck, TypeSpec


def named_decode(name: String, op: OpTypes) raises -> OpShape:
    """Every instance decodes, to the default shape."""
    return OpShape()


def named_effects(name: String, op: OpTypes) -> Effects:
    """Pure."""
    return Effects.pure()


def named(name: String) -> OpSpec:
    """An op that is only its name: funk's `Named`."""
    return OpSpec(name, named_decode, named_effects)


def toy() -> Dialect:
    """The dialect `toy`, which depends on the core."""
    return Dialect("toy").depends_on(core.NAME)


def register(mut r: Registry, var d: Dialect) -> Optional[RegistryError]:
    """Registers `d` in `r`: `None` if it registers, or why not."""
    try:
        r.register(d^)
    except e:
        return e^
    return None


def assert_ok(got: Optional[RegistryError]) raises:
    """Asserts that a registration succeeded."""
    if got:
        raise Error(String("Err(", got.value(), ")"))


def assert_err(
    got: Optional[RegistryError],
    kind: Int,
    dialect: Optional[String],
    word: Optional[String],
    msg: String = "",
) raises:
    """Asserts that a registration failed for `kind`, with the fields that
    funk's variant of that kind carries: its dialect, its word, or both."""
    if not got:
        raise Error(String("Ok(()), not an error of kind ", kind, " ", msg))
    ref e = got.value()
    assert_equal(e.kind, kind, String(e, " ", msg))
    if dialect:
        assert_equal(e.dialect, dialect.value(), String(e, " ", msg))
    if word:
        assert_equal(e.word, word.value(), String(e, " ", msg))


def assert_some(got: Optional[String], want: String) raises:
    """Asserts that `got` is `Some(want)`."""
    assert_true(Bool(got) and got.value() == want, want)


def test_registration_rejects_names_that_collide_or_cannot_be_written() raises:
    var r = core_registry()
    assert_err(
        register(r, Dialect("toy").op(named("add"))),
        RegistryError.OP_OUTSIDE_DIALECT,
        String("toy"),
        String("add"),
    )
    assert_err(
        register(r, toy().op(named("toy op"))),
        RegistryError.OP_NAME_NOT_A_WORD,
        None,
        String("toy op"),
    )
    assert_err(
        register(r, toy().op(named("toy.a")).op(named("toy.a"))),
        RegistryError.DUPLICATE_OP,
        None,
        String("toy.a"),
    )
    assert_err(
        register(r, Dialect("core")),
        RegistryError.DUPLICATE_DIALECT,
        String("core"),
        None,
    )
    assert_true(not r.op("toy.a"), "a failed registration changes nothing")
    assert_ok(register(r, toy().op(named("toy.a"))))
    assert_some(r.dialect_of("toy.a"), "toy")


def test_a_dialect_writes_its_ops_under_its_own_name() raises:
    var r = core_registry()
    var ops: List[String] = [
        "fine.a",
        "toyx.a",
        "to.a",
        "toy.",
        "toy.1",
        "toy..a",
    ]
    for op in ops:
        assert_err(
            register(r, toy().op(named(op))),
            RegistryError.OP_OUTSIDE_DIALECT,
            String("toy"),
            op,
            op,
        )
    assert_ok(register(r, toy().op(named("toy.a.b"))))
    assert_some(r.dialect_of("toy.a.b"), "toy")


def test_the_core_writes_bare_words() raises:
    var r = Registry()
    assert_err(
        register(r, Dialect(core.NAME).op(named("core.add"))),
        RegistryError.OP_OUTSIDE_DIALECT,
        String("core"),
        String("core.add"),
    )
    assert_ok(register(r, core.dialect()))
    assert_some(r.dialect_of("add"), "core")


def test_a_dialect_name_is_a_word_without_a_dot() raises:
    var r = core_registry()
    var names: List[String] = ["toy.x", "", "1toy", "a b"]
    for name in names:
        assert_err(
            register(r, Dialect(name)),
            RegistryError.DIALECT_NAME_NOT_A_PREFIX,
            name,
            None,
            name,
        )


def test_a_dependency_must_be_registered_first() raises:
    var r = Registry()
    assert_err(
        register(r, toy().op(named("toy.a"))),
        RegistryError.MISSING_DEPENDENCY,
        String("toy"),
        String("core"),
    )
    assert_true(not r.op("toy.a"))
    assert_ok(register(r, core.dialect()))
    assert_ok(register(r, toy().op(named("toy.a"))))
    var core_dep: List[String] = ["core"]
    assert_true(r.dependencies("toy") == Optional(core_dep^))
    assert_true(r.dependencies("core") == Optional(List[String]()))
    assert_true(not r.dependencies("gpu"))
    var gpu = (
        Dialect("gpu").depends_on("toy").depends_on("core").depends_on("toy")
    )
    assert_ok(register(r, gpu^))
    var deps: List[String] = ["toy", "core"]
    assert_true(r.dependencies("gpu") == Optional(deps^))
    assert_err(
        register(r, Dialect("self").depends_on("self")),
        RegistryError.MISSING_DEPENDENCY,
        String("self"),
        String("self"),
    )


def greedy(ty: Type) -> Optional[TypeCheck]:
    """A type family that claims every type it is asked about."""
    return TypeCheck.invalid("claimed by toy")


def malformed(c: TypeCheck, why: String) raises -> String:
    """The reason of a type that does not decode, or fails with `why`."""
    match c:
        case .malformed(m):
            return m
        case _:
            raise Error(why)


def test_a_type_goes_only_to_the_dialect_its_head_word_names() raises:
    var r = core_registry()
    try:
        r.register(toy().with_types(TypeSpec(greedy)))
    except e:
        raise Error(String("toy registers: ", e))
    assert_true(r.check_type(Type.word("i32")) == TypeCheck.valid())
    assert_true(
        r.check_type(Type.word("toy.tok"))
        == TypeCheck.invalid("claimed by toy")
    )
    assert_true(
        r.check_type(Type.app("toy.vec", List[Attr]()))
        == TypeCheck.invalid("claimed by toy")
    )
    var why = malformed(
        r.check_type(Type.word("gpu.mem")),
        "a type of a dialect that is not registered does not decode",
    )
    assert_true("no dialect named gpu is registered" in why, why)
    why = malformed(
        r.check_type(Type.word("u8")),
        "a bare word that the core does not claim does not decode",
    )
    assert_true("u8 is not a type of core" in why, why)
    why = malformed(
        Registry().check_type(Type.word("i8")),
        "a bare word does not decode without the core",
    )
    assert_true("no dialect named core is registered" in why, why)


def test_a_dialect_that_claims_no_type_leaves_its_words_undecoded() raises:
    var r = core_registry()
    try:
        r.register(toy())
    except e:
        raise Error(String("toy registers: ", e))
    var why = malformed(r.check_type(Type.word("toy.tok")), "toy has no types")
    assert_true("toy.tok is not a type of toy" in why, why)


def test_only_the_explicit_shape_picks_a_callee() raises:
    var symbols: List[String] = ["f"]
    var regions: List[String] = ["toy.region"]
    var original = OpShape(False, 0, symbols.copy(), regions.copy())
    var fixed = OpShape(False, 0, symbols.copy(), regions.copy(), False)
    var picked = OpShape(False, 0, symbols.copy(), regions.copy(), True)
    assert_true(original == fixed)
    assert_true(picked.picks_callee)
    assert_equal(picked.symbols, original.symbols)
    assert_equal(picked.regions, original.regions)
    assert_true(not OpShape().picks_callee)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
