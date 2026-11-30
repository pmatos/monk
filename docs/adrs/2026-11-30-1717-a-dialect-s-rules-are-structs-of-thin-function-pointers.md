# A dialect's rules are structs of thin function pointers

Status: accepted
Tier: implementation; area: rust-ir-and-tools

## Decision

- **Specs.** monk's `OpSpec`, `TypeSpec`, `FuncSpec`, `RegionKindSpec`
  and `ItemKindSpec`, in `src/monk_ir/registry/spec.mojo`, are structs.
  Each holds one thin function pointer per question that funk's trait of
  the same name asks, such as `decode`, `check` and `effects`.
- **Defaults.** A question that funk's trait answers by a default method has
  a default function, such as `no_check`, and a builder method that
  replaces it, such as `with_check`.
- **State.** Each function of an op gets the op's name. An op family's
  file gives the same functions to each of its ops, and they read the name
  where funk's family structs read a field: `Division("sdiv", true)`
  becomes a test of the name. A family of many ops gives a function that
  returns their specs.
- **Errors.** A rule that funk writes as `Result<_, String>` raises an
  `Error` whose text is funk's message.
- **Contexts.** `OpContext` and `FuncContext` own a `SymbolTable` that
  keeps copies of the function types, layouts and globals of one symbol
  table, so a rule needs no reference into the module.

## Why

Mojo's nightly has no trait objects, and a function type without `thin` is
a trait, which a struct field may not have. A thin function pointer is a
concrete type, so a list of specs can hold every dialect's ops, the toy
dialects of the tests included, and a new dialect registers without a
change to the IR, the parser or the verifier (G0, ADR-2026-10-29-2016).

## Rejected alternatives

- A closed union of every op: a new dialect would change the IR, which G0
  forbids.
- Generic registries parametrized by a spec trait: one registry could not
  hold the ops of dialects whose spec types differ.
- Contexts that hold pointers into the module: each function pointer type
  would need an origin parameter, which thin pointers cannot take generically.
