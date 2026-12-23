# What the corpus texts test: globals

This page continues [texts.md](texts.md): it lists the texts of the koan
test corpus that test globals and their address `globaladdr` (#49), in
the order their stages added them, and those of the address of a function
`funcaddr` (#48), a starting allocation as a global is. Paths are relative to `tests/koan/`.

The texts of #49's first stage hold globals, core items of units and
addresses
([ADR-2026-11-19-0124](../adrs/2026-11-19-0124-a-global-is-a-core-item-of-units-and-addresses.md)).
`globals` holds constant, exported and all-zero globals of the default
memory, a table of pointers and a global that points into itself, beside a
function that runs on both sides. `globals-memories` holds globals of a
memory of 16-bit units and of a nested module. `reject/global.toml` holds
the texts that do not decode and those that validation rejects. Stage 2a
made a run start with its table's globals, so a run's own allocations take
the ids after them.

The texts of #49's second stage use `globaladdr`. `globaladdr` reads a
constant global unit by unit, the zeros past its initializer included,
follows a table of pointers held by `addr` pieces, writes a global through
a pointer that the table holds, and stores to a constant global, which is
UB. `globaladdr-memories` does the same in a memory of 16-bit units and in
a nested module, whose run holds its own table's globals only.
`reject/globaladdr.toml` holds the texts that do not decode and those that
name no global of the op's table or a global of another memory.

#49's third stage places globals in native code
([x86-64-backend-lowering-memory.md](../decisions/x86-64-backend-lowering-memory.md#globals)),
so each test of `globaladdr` whose run is not UB runs as native code too,
`@addresses`, which returns three globals' addresses, among them (#46
stage 2). `globals-programs` runs programs on both: a
constant, exported table of pointers at offsets into an array, a list of
nodes linked by `addr` pieces and walked in a loop, a counter that a called
function bumps on each pass of a loop, a copy of a constant global into an
all-zero exported one, a global that points into itself, whose two
addresses differ by 8, and a global of a second memory of bytes, aligned to
256, whose address modulo 256 is 0 under every address policy. No test
returns an address. The tests of `globals-memories` and
`globaladdr-memories` stay interpreter-only, since the backend realises
neither a memory of 16-bit units nor a nested module's functions.

The texts of #48's second stage use `funcaddr`
([semantics-m1-functions.md](../decisions/semantics-m1-functions.md)).
`funcaddr` returns two functions' addresses, the allocations after the
table's globals; loads, stores and moved loads through one, each UB, since
a function's allocation has no unit; the distance of two exposed
functions' addresses, 2 under the canonical layout; an exposed address
turned back into the function's pointer; tables of function pointers on
the stack and in a global, stored and loaded back; and a nested module's
function, whose run holds its own table's function only. Its tests are
interpreter-only until the backend lowers `funcaddr` (#48 stage 4).
`reject/funcaddr.toml` holds the texts that do not decode and those that
name no function of the op's table, an external declaration's symbol
included, or give a pointer of another memory, and `reject/alloca.toml`
an `alloca` of the kind `function`. Stage 2 also moved the expected
pointers of `alloca`, `globals`, `globals-memories`, `memcpy` and
`pointer-store`: a run's own allocations in memory 0 now follow the
table's functions'.

The text of #182 lets an initializer name external declarations, as the
human ruled on 2026-12-05. `globals-extern` holds a constant table of the
addresses of a declaration and a variadic one, and one 3 units past the
first: its entries are the pointers that `funcaddr` gives, a call through
each runs the external-call rule at a scripted world, and a call through
the moved entry is UB. Its tests with `expect` pin those pointers on
`koan-ref`, and its differential tests run in the scripted test build,
where each entry holds the declaration's stub (#178): no C library
defines its variadic declaration. `globals-extern-native` judges
such addresses in native code: a writable table that names `@abs` and
nothing else, a constant one, `funcaddr`, and the escaped writable table:
in the scripted test build each address is the declaration's stub, and in
`monk build` its canonical PLT entry. `reject/global.toml` no
longer rejects such an initializer, and rejects a nested global that
names its parent's declaration.

`globals-exposed-order` checks the order that the canonical layout gives
exposed globals (#105): a run makes its table's globals before anything
it allocates, so under `koan-ref`'s canonical policy an exposed global's
address is below an exposed `alloca`'s in the same memory, whichever of
the two is exposed first, in memory 0 and in a second memory of bytes.
Its tests are interpreter-only, as tests that depend on an address are.
