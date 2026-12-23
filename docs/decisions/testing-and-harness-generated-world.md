# Current decisions: the world modules of generated programs

This page continues
[testing-and-harness-generated.md](testing-and-harness-generated.md). It says
what holds today for the generated module whose events a scripted world
answers: the calls to an external declaration and back to the program
(#51), the aggregates passed by value to and from the world (#53), and
inline assembly (#52). It is the record: when this page and an
ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610).

## Calls to the world

Each seed also writes `program-SEED-world.koan` and its sidecar
(`world.mojo`, #47, #51). Its `@world.exchange` passes the address of a
private stack byte and its `i8` argument to the external declaration
`@world.reply`, then loads the byte. The seed chooses the declaration's
result width, its extension marker, whether it is variadic and takes one
more argument, and whether it is `nocallback`. Each of its two runs carries
a `world` script: the reply and a `store` action that writes a new byte
through the escaped address. On about half the seeds whose declaration is
not `nocallback`, the module also exports `@world.bump`, which adds a
constant to the byte at its pointer argument and returns the byte it read.
Each script then calls it back on the escaped address before it answers, on
about half of the runs with a `store` action on the request that writes the
byte first, so the run returns the reply and the byte the callback found
plus the constant, wrapped to `i8`. The world discards what the callback
returns, so the harness does not check it. `koan-ref` must find that the
script fits the run and return the reply and the byte that the generator
stated. Both tools must accept and reprint the module. A script answers the
call's event but does not state its arguments, and the harness compares
only the returned values, so the seed's marker, variadic and `nocallback`
choices are checked by validation, by the printers and by the script
fitting the run, not by the call's recorded arguments, which a native
comparison would judge. The seed's module draws from its own
stream, apart from its program's and its text's. In a planted bug,
`koan-ref` dropped the actions of each answer and callback request it read.
The 22 runs of seeds 0 to 15 whose answer writes through a `store` action
and the 3 whose callback request does then failed, and nothing else did. On
seed 1, `koan-ref` returned `[16293, 19, 65]`, the argument still in the
byte, where the generator stated `[16293, 36, 65]`; on seed 0, it returned
`[-61, 42]`, the argument 28 plus the constant 14, where the generator
stated `[-61, 119]`, the stored 105 plus 14. In another, `koan-ref` took
every exported function for a private one. The 10 callback runs of seeds 0
to 15, on seeds 0, 6, 7, 9 and 15, then failed, as the script calling a
private function that never escaped, and nothing else did.

On about half the seeds `@world.exchange` calls `@world.reply` through its
address instead (#48, #177): `funcaddr @world.reply`, then a
`call_indirect` whose `params` and `results` are the call's own types,
which runs the external-call rule as the direct call does. That choice is
drawn after the runs, so the scripts, the stated results and every other
line of the module are those of the direct call. In a planted bug, monk's
`funcaddr` again named only definitions, as before #177. The 10 world
modules of seeds 0 to 15 that call through the address, on seeds 3, 4, 5,
6, 8, 9, 10, 11, 12 and 14, then failed, as `monk verify` rejecting what
`koan-ref validate` accepts, and nothing else did.

On about half of the seeds that call through the address, the address
comes from a global instead (#182, #217). `@world.table` holds two 8-byte
slots, `const` or not, initialized with `addr(@world.reply)` and
`addr(@world.reply, K)`, K from 1 to 64, in an order the seed chooses.
`@world.exchange` loads the first slot through `globaladdr` and `ptradd`
and calls it with `call_indirect`, then loads the second and returns it
last, so each run also states `ptr(ID, K)`, ID being the declaration's id
after the table and the definitions. The table is drawn after every other
draw, so a seed without it writes the module and runs it had before.
In a planted bug, monk's validation of initializers again named only
globals and definitions, as before #217. Of seeds 0 to 499 and the
regression seeds, the 127 world modules with the table, 3 of them among
seeds 0 to 15 (seeds 9, 11 and 14, none `const`), then failed, as
`monk verify` rejecting what `koan-ref validate` accepts, and nothing else
did.

Volatile accesses are world events (#50, #168), each answered at the
script's cursor. On about half the seeds the store of the argument is
volatile, and the script opens with its empty `answer`. On about half, a
volatile load of the byte comes before the plain one, the function returns
its value third, and the script ends with `answer V`, where V is not the
byte the plain load then finds, which the volatile load leaves in place. On
about half the seeds that export `@world.bump`, the callback's store is
volatile, and its empty `answer` follows the request's actions. These
choices are drawn after the others, so a seed without a volatile access
writes the module and runs it had before. In a planted bug, monk's
validation refused `volatile` on a store. The 7 world modules of seeds 0
to 15 with a volatile store, on seeds 0, 3, 4, 7, 10, 12 and 13, then
failed, as `monk verify` rejecting what `koan-ref validate` accepts, and
nothing else did.

Each run is also judged against native code (#47), as a corpus test at a
scripted world is
([testing-and-harness-native-worlds.md](testing-and-harness-native-worlds.md)):
the harness builds the module for the run's script and compares the trace
and end with `koan-ref`'s, in a second report line, `native ...`. Without
the test builder the runs stay on `koan-ref` alone, and the counts say so.
The human accepted the CI time this costs on 2026-12-09 (#47, option A),
and the nightly's fresh seeds run as two jobs of 5,000 each.
In a planted bug, monk's scripted build called a declaration's address
through the canonical stub, as before #223. The 10 runs of seeds 0 to 15
that call a variadic declaration through its address, on seeds 3, 8, 9, 11
and 12, then failed natively, and nothing else did. In another, monk's
data emitter dropped the addend of a declaration's address in an
initializer. The 6 runs of seeds 0 to 15 with `@world.table`, on seeds 9,
11 and 14, then failed natively, as the moved pointer the run returned
disagreeing with the machine's bytes, and nothing else did.

## Aggregates passed by value to the world

About one seed in four also writes `program-SEED-byvalue.koan` and its
sidecar (`world_byvalue.mojo`, #47, #53's stage 8). Each of its runs costs
a native build, as a world module's run does, about 0.9 s locally, so
every seed would add about 15 minutes to `koan-random` and push the
nightly's fresh-seed jobs past their 300-minute limit. Its `@byvalue.main` fills an
aggregate in its stack and passes it `byval` to the external declaration
`@byvalue.send`, among up to six `i64` constants, then gets one as the
`sret` result of `@byvalue.fill`. The layouts are drawn as
`aggregates.shape` draws them, without pointer fields, so the copies take
each System V class. Each run's script answers `send`, may store over the
world's copy, which the caller's aggregate must not see, and fills
`fill`'s slot by its stores, little-endian. On about half the seeds the
module exports `@byvalue.peek`, which takes the world's copy `byval` and
stores over its own, and on about half `@byvalue.build`, which returns an
`sret` aggregate to the world. The world calls each back before it answers
`send`. A callback's `sret` slot escapes, so `fill`'s slot is then the
escaped allocation of handle 2, not 1. The run returns the answer, the
caller's first field and the filled fields, as stated, and the harness
compares both runs with the scripted native build, its trace and its
escaped memory included.

In a planted backend bug, a callee's `ret` copied one byte less of its
`sret` aggregate into the caller's slot. Of the 256 runs of the 128
byvalue modules among seeds 0 to 499, 26 then failed natively, on 15 of
the 62 seeds that export `@byvalue.build`, as the callback giving its
aggregate back in other bytes, and nothing else did. The other seeds'
last byte is padding, which no run reads.

On about half the seeds `@byvalue.main` calls `send` through its
`funcaddr` and a `call_indirect`, and on about half `fill`, which copy
and fill as the declaration's markers say, as a direct call does. The
seed draws these last, so its runs are those of the module with direct
calls. The native build before #387 fails 190 of the 256 runs of seeds 0
to 499, on 95 of the 99 seeds with an indirect call, and no other run;
the four others pass an aggregate larger than 16 bytes to `send`.

## Inline assembly

Each seed also writes `program-SEED-asm.koan` and its sidecar
(`assembly.mojo`, #47, #52). `@asm.entry` runs host blocks on its `i8`
argument: a pure block is answered by a keyed row, an `observable` one by
the next ordered answer, and about half put a `may_ub` block first,
answered by a target exception or, when the run returns, an empty answer.
Each run states the values the blocks give.

On about half the seeds, drawn after every other draw so that the other
seeds keep their module and runs, `@asm.entry` then calls the external
`@asm.ask` on two stack bytes, and the world calls back the exported
`@asm.back` before it answers (#197). The callback runs a keyed and an
observable block beside a volatile store, and on about half of those
seeds after a volatile load, so the callback's blocks and accesses take
their answers from the run's one ordered cursor and its keyed row from the
run's one table. The run states the reply and both bytes, which the
callback writes, as well. Every run is interpreter-only, since the backend
rejects `asm`, so the harness builds none of this module's code.
In a planted bug, `koan-ref` lost the keyed rows that follow the first
callback request, as a callback that did not share the run's table would.
The 311 runs of seeds 0 to 499 that call back, in 195 seeds, then failed
as a script that does not fit, with no keyed answer for the callback's
block, and nothing else did; among seeds 0 to 15, those are the 7 runs of
seeds 6, 11, 12 and 13.
