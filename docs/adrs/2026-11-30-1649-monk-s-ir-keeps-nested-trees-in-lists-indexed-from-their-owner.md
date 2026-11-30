# monk's IR keeps nested trees in lists, indexed from their owner

Status: accepted
Tier: implementation; area: rust-ir-and-tools

## Decision

- **Attributes.** An `Attr` holds its whole tree as one list of nodes in
  depth-first order. Each node keeps its kind, its text, its number of
  arguments and the size of the tree under it. The layout is canonical, so
  two attributes are equal exactly when their lists are. `arg(i)` and
  `args()` give copies of the arguments.
- **Regions.** A function's `Body` keeps its own region's kind and blocks,
  and every region nested in them, at any depth, in one list, `inner`. An
  op's `regions` are indices into the `inner` of the body that holds it.
  `Body.parts()` walks the body in funk's depth-first order.
- **Nested modules.** A `Module` keeps every module nested in it, at any
  depth, in one list, `nested`. An `Item.module` holds an index into it.
  `Module.tables()` gives the symbol tables in funk's order.
- **Equality** of a body and of a module compares the trees, wherever
  their parts are kept in the lists.
- **Not ported:** Rust's `Debug` text, which only funk's tests read, and
  `Hash`, which no map keyed by an IR value uses.

The human ruled on 2026-11-30 (pmatos/monk#1) that monk's trees live in
arenas.

## Why

Mojo's nightly rejects a type that holds itself, even through `List` or
`ArcPointer` (pmatos/monk#4). Lists of nodes keep koan's unlimited nesting
(ADR-2026-10-30-1549): every walk keeps its path on the heap, so a million
levels copy, compare and print on a small stack. A function still owns all
of its body, so a function stays isolated from above (ADR-2026-10-29-2011).
Most code reads a body's own blocks and a module's own items, so those keep
funk's field names, `f.body.blocks` and `m.items`.

## Rejected alternatives

- One arena for the whole module, attributes included: an attribute or a
  type is built, copied and compared away from any module, by the dialects'
  specs, the generators and the tests.
- Each op holding its regions as a flattened tree of a second type: code
  would read a nested region differently from a function's own blocks, and
  a walk would copy each level to read it.
