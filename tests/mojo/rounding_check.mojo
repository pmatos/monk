"""The check that funk's `rounding.rs` keeps for its tests: an op that rounds
decodes with every mode, and validation accepts `rne` alone."""

from std.testing import assert_true

from monk_ir.dialects.core.rounding import rounding_modes
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.module import Module
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def assert_every_mode_decodes_and_only_rne_validates(
    spec: OpSpec, operands: List[Type], results: List[Type]
) raises:
    """Checks that `spec`, an op that rounds, decodes at the given types with
    every mode and that its check accepts `rne` alone."""
    var cx = OpContext(Module().symbols(), "f", List[Type]())
    for mode in rounding_modes():
        var op = OpTypes(
            [Attr.app("round", [Attr.word(mode)])],
            operands.copy(),
            results.copy(),
        )
        assert_true(spec.decode(spec.name, op) == OpShape(), mode)
        var err = Optional[String](None)
        try:
            spec.check(spec.name, cx, op)
        except e:
            err = String(e)
        if not err:
            assert_true(mode == "rne", mode)
        else:
            var e = err.value()
            assert_true(
                mode != "rne" and String("not round(", mode, ")") in e, e
            )
