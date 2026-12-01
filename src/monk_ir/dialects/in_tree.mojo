"""The dialects in tree, registered: the core and `gpu`
(ADR-2026-11-09-1545). The port of funk's `dialects::in_tree`."""


from monk_ir.dialects import gpu
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.registry.registry import Registry
from monk_sys.panic import panic


def in_tree() -> Registry:
    """The dialects in tree, registered: the core and `gpu`. `monk` reads
    these, as `koan-ref fmt`, `koan-ref validate` and `koan-ref run` read
    `CoreGpu`."""
    var r = core_registry()
    try:
        r.register(gpu.dialect())
    except e:
        panic(String("the gpu dialect registers beside the core: ", e))
    return r^
