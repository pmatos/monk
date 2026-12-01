"""Lowering a module's functions to assembly
(`docs/decisions/x86-64-backend.md#frames-and-slots`): the port of funk's
`lower/`. `module` holds the driver, `lowering` the table of op
families, `cx` what an op's lowering sees, and each op family of the core
dialect has a file of its own, as in monk_ir's `dialects/core/`.
"""
