# Current decisions: the x86-64 backend, the function ABI

This page continues [x86-64-backend.md](x86-64-backend.md). It says what holds
today for how a monk function looks from outside: its convention, its symbol,
and how it takes arguments and returns results. It is the record: when this
page and an ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610).

## Convention and symbols

A monk function uses System V AMD64. Its ELF function symbol is local by
default. `func export @f` defines a global symbol that C can call by name.
The human chose internal linkage as the default on 2026-11-10 (#61).
`%rsp` is 16-byte aligned at each call. `%rbx`, `%rbp` and `%r12` to `%r15` are callee-saved
(ADR-2026-10-30-1232).

A koan name that is a word starting with a letter is its own symbol. A word
holds letters, digits, `_` and `.`. Every other name, including every name that
starts with `_`, is `__funk_sym_` followed by its UTF-8 bytes in lower-case
hexadecimal. So `@"a b"` is `__funk_sym_612062`, and `@""` is `__funk_sym_`.
The mapping is one-to-one, and never gives a name that the toolchain, such as
`ld`'s `_end` and `__bss_start`, or monk's runtime (`__funk_`) defines
(ADR-2026-10-30-1232).

An external declaration's symbol is its name, as it is, so that `@_exit` and
`@__errno_location` name the C functions they declare. The backend reports a
call to a declaration whose name is not a word, or starts with `__funk`, which
the runtime and the mapping above own. The scripted native test build is
the exception: it hex-encodes every declaration's name into its observer
symbol ([x86-64-backend-scripted.md](x86-64-backend-scripted.md#scripted-native-test-builds)).
Rejected: mapping a declaration's name as a definition's, which would turn
every C name that starts with `_` into an undefined `__funk_sym_` symbol.

C can call an exported function whose name is a word starting with a letter
by that name. The C and C++ frontend (M4) will need exact link names, such as
`_ZN3foo3barEv`. How a function states its link name is then decided by
editing ADR-2026-10-30-1232 in place.

Rejected: quoted symbols for every name, since ELF names cannot hold NUL and
names with spaces or control characters confuse the tools that read symbol
tables; hexadecimal for every name, since `@add3` would not be callable from C
as `add3`; and keeping names that start with `_`, since `_end` and
`__bss_start` would silently become the linker's addresses
(ADR-2026-10-30-1232).

### Indirect calls to external declarations

`funcaddr` of a declaration loads its C symbol's GOT entry
(`@GOTPCREL`), so the module works in a PIE or shared library as well as in
the executable that `monk build` links. That executable also holds an
absolute `.quad` of each declaration whose address the module takes, which
makes the linker give the function its canonical PLT address. C code in the
executable and the module then see one pointer for it.

A `call_indirect` places its arguments, then calls through the pointer
(`%r11`). Two targets of the same koan types may need different extensions,
so the site first compares the pointer with each target that marks a
parameter, a definition by `leaq` and a declaration through a `.weakref`
alias's GOT entry, and calls a match with its extensions. The weak alias
keeps a candidate that nothing else names from having to link. The other
targets take the unextended call, which sets `%al` when a variadic
declaration is among the site's targets. The stack bound counts each
declaration target as a call into C, as a direct call to it counts: with
the callback allowance unless it promises `nocallback` (#48). A scripted
test build sends a declaration's direct calls to the observer's stubs, so
a declaration's address there, from `funcaddr` or a global's initializer
(#182), is its stub's, and a site compares only
with declarations whose address the module takes; the stack bound still
counts every declaration the site accepts. A variadic declaration has a
stub per list of extra types, so its address is a canonical stub: the site
compares with it and calls the stub for its own extra types, and C that
calls the canonical stub stops the run. The human ruled so on 2026-12-05
(#178); rejected: refusing a variadic declaration's address in a scripted
build.

Rejected: taking a declaration's address with `leaq sym(%rip)`, which a PIE
cannot link; and one unextended call for every target, which a C callee
that relies on the extension of an `i8 sext` argument misreads.

## Arguments

Integer arguments go in `%rdi`, `%rsi`, `%rdx`, `%rcx`, `%r8` and `%r9`, then on
the stack, the first stack eightbyte at `8(%rsp)` on entry. A monk function
reads only the low `N` bits of each `iN` argument (ADR-2026-10-30-1232).

`abi.layout` (`src/monk_x86_64/abi/layout.mojo`) maps a call's arguments,
each of one or two eightbytes, to their places by System V's rules. An `i128`
is two eightbytes of class INTEGER. It goes in two registers when two are free.
Otherwise all of it goes on the stack, aligned to 16 bytes, and a register left
free goes to a later argument. The stack area is padded to a multiple of 16. So
a call with `i128` arguments may leave a register unused and a hole on the
stack. Its tests pin the layouts that gcc 16 and clang give these C prototypes,
with `long` for one eightbyte:

- `g1(long a, b, c, d, e, __int128 x, long y)`: `x` at 0 and 8 above `%rsp` at
  the call, and `y` in `%r9`.
- `g2(long a, b, c, d, e, f, s, __int128 x, long t)`: `s` at 0, a hole, `x` at
  16, `t` at 32, and 48 bytes in all.
- `g3(__int128 a, b, c, d, long e)`: `a`, `b` and `c` in register pairs, `d` at
  0, `e` at 16.
- `g4(long a, __int128 b, c, d)`: `d` at 0, and `%r9` unused.

The caller, the callee's prologue, the entry wrapper and the executable's stack
figure all read this one layout, so they cannot disagree. The caller pushes the
stack area from the top down, one `pushq` per eightbyte, high half before low
half, and a hole as `subq $8, %rsp`; then it loads the registers. The callee
stores each eightbyte from its register, or from `16 + offset(%rbp)` for one at
`offset` above `%rsp` at the call.

Rejected: splitting an `i128` between `%r9` and the stack, or leaving it
unaligned on the stack, which is not System V, so a C caller would disagree;
and passing an `i128` by reference to a copy, which costs a copy per call and
is not how C calls a function that takes an `__int128`.

## Floats in SSE registers

The backend follows System V's classes for `f32` and `f64`: an `f32` or `f64`
eightbyte is of class SSE. An `f32` or `f64` argument takes the next of `%xmm0`
to `%xmm7`, counted apart from the integer registers, or else the next
eightbyte of the stack, in the order of the arguments. `abi.layout` places it
with the others.

Among the results, which keep one eightbyte per member, an SSE eightbyte comes
back in the next of `%xmm0` and `%xmm1`, and an INTEGER one in the next of
`%rax` and `%rdx`. So `f64, i64` comes back in `%xmm0` and `%rax`, as C returns
`struct { double a; long b; }`. Three eightbytes or more go in the result area,
as below. So C calls a monk function with float parameters and results as it
calls one declared with `float` and `double`.

## Results

koan functions and calls have any number of results (ADR-2026-10-29-2008). A
monk function returns them as System V returns a C structure with one member
per result, in order (ADR-2026-10-30-1232). C can call an exported monk function by its symbol or an internal function
through a pointer to it.

Each member is aligned to 8 bytes, or to 16 for an `i128`. A result of at most
64 bits takes one eightbyte of its own. An `i128` takes two, at an offset that
is a multiple of 16, its low half first. To C, results `T1, ..., Tn` are
`struct { M1; ...; Mn; }`. For a result of at most 64 bits, `Mk` is
`_Alignas(8) Ck rk`, where `Ck` is `_Bool`, `intN_t` or `uintN_t` as its width
says. For an `i128`, `Mk` is `__int128 rk`, with no `_Alignas`, since C forbids
`_Alignas` to lower an alignment.

A function with no results returns nothing. One or two eightbytes come back in
registers, the first in `%rax` and the second in `%rdx`. So one `i128` comes
back in `%rdx:%rax`, and next to any other result an `i128` goes in memory.

Three eightbytes or more all go in memory. The caller passes the address of a
result area as the first argument, in `%rdi`, as C passes the address of a
structure that it returns in memory. The call's own arguments follow it, so its
fifth goes in `%r9`, and an `i128` argument looks for its pair from `%rsi` on.
The layout reads the address first everywhere: the prologue builds its list
with `abi.passed`, and `lower/call.mojo` and the entry wrapper pass it as their
first `Arg`. The stack figure uses the outgoing bytes returned by the emitter.

Each result is at the next offset that is a multiple of its alignment, and the
area's size is rounded up to 16 bytes. The callee keeps the address in a slot
of its frame. Its `ret` writes every result to the area and returns the address
in `%rax`. The area is in the caller's frame, at its bottom
([x86-64-backend.md](x86-64-backend.md#frames-and-slots)), and each call
reuses it. The caller copies each result into its slot right after the call.
The entry wrapper is a caller like any other.

An `iN` result occupies the low `N` bits of its eightbyte. The function's
`sext` and `zext` result markers extend a narrow integer by sign or by zero
before returning it in a register or storing it in the caller's result
area (ADR-2026-11-09-1547). An unmarked result leaves the upper bits
unspecified. The caller stores each eightbyte as it comes, with no extension.
`src/monk_x86_64/abi/results.mojo` lays out and emits both sides: what
`ret` gives and what a caller receives. The lowering of `ret` and `call` and the
entry wrapper all use it.

Rejected: more return registers before memory, as Swift returns four, and a
monk-only result area with its address in a register that carries no argument.
Either way C could not call a function of three or more results, and the
backend would keep two conventions. Also rejected: packing narrow results as C
lays out their natural types, since every `ret` and call would pack and unpack;
the call's result slots as the area, since slots run down from `%rbp` while a
structure runs up; and an area below the frame at each call, which would need
probing and would delay the call's cleanup (ADR-2026-10-30-1232).

## Aggregates

A `byval` parameter or an `sret` result passes an aggregate whose layout
the backend classifies by System V's rules (ADR-2026-11-09-1550). #53
builds this in stages; `abi.aggregate`
(`src/monk_x86_64/abi/aggregate.mojo`) holds the classification, and
`abi.layout.place` and `abi.returned` where an aggregate passes and comes
back, and `lower/byvalue.mojo` the calls between monk functions (stage 6).

Each eightbyte of the layout gets a class from the fields that overlap it,
merged by the psABI's rules in their order: equal classes stay, NO_CLASS
gives way, MEMORY wins, then INTEGER, then X87 or X87UP with another class
is MEMORY, and SSE otherwise. An integer or a pointer is INTEGER; `f16`,
`bf16`, `f32` and `f64` are SSE; `f128` is SSE then SSEUP, as
`__float128`; `float(15, 64)` is X87 then X87UP, as `long double`. A float
format that no C type has is INTEGER: its bits are bytes, as an integer's
are. This is the agent's choice in #53's stage 2, since no C ABI says.
Rejected: MEMORY for such a format, which would send a small aggregate of
`fp8` values to the stack for no ABI's sake.

After the merge, an aggregate of more than two eightbytes passes in memory,
as does one with a MEMORY eightbyte or an X87UP not after X87. An argument
with X87 passes in memory, while a result of exactly X87 then X87UP comes
back in `%st0`, as gcc returns `struct { long double x; }`. An eightbyte
that no field overlaps is NO_CLASS and takes no register, and a layout of
size 0 passes nothing. Tests pin each case to what gcc 16 gives the same C
structure (`tests/mojo/test_x86_64_abi_aggregate.mojo`).

A `byval` argument in registers takes, for each INTEGER eightbyte, the next
free general-purpose register, for each SSE eightbyte the next free SSE
register, and for SSEUP the high half of the SSE register before it, when
all of its eightbytes fit. Otherwise, and when it passes in memory, it is
copied onto the stack whole, in the eightbytes that cover its size, at the
next offset that is a multiple of its alignment and of 8, and the registers
left free go to later arguments, as for an `i128`. The stack area is
aligned to the largest alignment of an aggregate on it, so one aligned to
32 needs a call site aligned to 32, as gcc lays out `_Alignas(32)`. An
`sret` result in registers comes back in `%rax` and `%rdx` for its
INTEGER eightbytes and `%xmm0` and `%xmm1` for its SSE ones, in order, an
SSEUP eightbyte in the high half of the SSE register before it, and X87
then X87UP in `%st0`; one
in memory comes back through an address that the caller passes first, in
`%rdi`, and the callee returns in `%rax`, as monk's result area does
(ADR-2026-10-30-1232). Tests pin each case that C can write to gcc 16
(`tests/mojo/test_x86_64_abi_place.mojo`).

Between monk functions (stage 6), a caller loads a `byval` aggregate's
eightbytes through its pointer, reading no byte past its size, or copies
it whole onto the stack; a stack area aligned past 16 bytes realigns
`%rsp` and restores it from a frame slot. The callee's copy is the
caller's stack copy, or 16 bytes of its own frame where its prologue
stores the registers. The caller makes an `sret` result's memory as an
`alloca` does, before the arguments, since it lives until the caller
returns (#53, Q1 A); the callee's `ret` reads its pointer's aggregate
into the result registers or copies it into that memory. A tail call
builds aggregate stack arguments below `%rsp` before it moves them up,
since a source may be the caller's own copy, and needs the caller's
`sret` convention. Calls to and from C functions (stage 7) pass them the
same way, callbacks included.

A build that tracks provenance (stage 8) copies them as the spec does
(`lower/provenance.mojo`): a `byval` copy reads its source's pointer
fragments, the callee's `ret` fills the caller's `sret` slot before its
frame is left, and a tail hop keeps the slot. The run's first function's
slot lives for the whole run. A scripted build's world stubs take and
give aggregates as C does, which needs the call's packet, so a scripted
build passes an aggregate to C only when it tracks provenance
(`scripts/harness/world_aggregates.py`).

## The unmarked `i1` result

The backend returns an unmarked `i1` result as 0 or 1 in all 64 bits, in `%rax` or in
its eightbyte among several results, so C reads a `_Bool` member as it expects.
No caller, monk's own code included, may rely on the bits above bit 0 of an
unmarked `i1` result. A caller that needs a C `_Bool` relies on the `zext`
marker (ADR-2026-11-09-1547). The runtime reads an `i1` result by bit 0
(ADR-2026-10-30-1232).

The human ruled this on pmatos/funk#251 on 2026-11-11, choosing option A: an unmarked
`i1` promises nothing, and the backend may keep returning 0 or 1. So a later
backend or pass may return an unmarked `i1` with any upper bits. Rejected:
keeping the guarantee, which would hold every unmarked `i1` result to more than
ADR-2026-11-09-1547 promises.

## Calls between monk functions

An unmarked integer argument passes as its slot holds it. The callee reads
only the low `N` bits. For a fixed parameter marked `sext` or `zext`,
the caller sign- or zero-extends that value before placing it in its
argument register or stack eightbyte. This applies to local definitions,
external declarations, and executable entry wrappers. A `zext` `i1`
passes as a C `_Bool`. A variadic declaration sets `%al` to the number
of SSE registers occupied by all of its arguments, from zero to eight,
including fixed parameters (ADR-2026-11-09-1547). An argument after `...`
passes as its type says, with no extension and no promotion: a frontend
applies C's default argument promotions, an `i8` or `i16` to `i32` and an
`f32` to `f64`, before the call.

Rejected: extending as C does, `i8` and `i16` to 32 bits and `i1` to 0 or 1.
koan types carry no sign, so a monk caller would have to guess one, and a monk
callee ignores the extension anyway. Also rejected: extending every argument to
64 bits by sign, from which a monk callee gains nothing either.

## Proper tail calls

A proper tail call reuses the caller's frame and returns to the caller's
caller. How its arguments are placed, how the result area's address is
forwarded, and the condition on its stack arguments are on
[x86-64-backend-tail-calls.md](x86-64-backend-tail-calls.md).

## One emitter for monk calls

`abi.call` is the one emitter of outgoing monk calls. It emits a complete call
from a koan function name and argument slots in parameter order. It owns
register selection, reverse pushes, padding, symbol spelling and cleanup, and
applies the signature's integer extensions. Koan call lowering and the entry
wrapper both use it, and both restore outgoing space right after the call.
Cleanup leaves the result in `%rax` and restores alignment. A proper tail call
reads the same layout and extensions from `abi.placed` and writes its stack
arguments with `abi.forward` instead of pushing them.

The emitter returns its peak outgoing argument bytes, padding included and the
return address excluded. Lowering records them for its stack calculation;
entry generation owns wrapper sizes, runtime space and rounding. The emitter
checks that cleanup fits a signed 32-bit immediate before it writes assembly. Its callers
keep width checks, located diagnostics and result storage or printing. Koan call
lowering collects argument slots before it emits, so a failed lookup cannot
leave a call half written. The emitter is internal to the x86-64 crate.

The wrapper's calls of the runtime and calls of the `i128` division and `fma`
routines are plain `call`s, outside `abi.call`.

Rejected: a separate call layout with a cleanup choice, which gives callers a
lifetime rule and an argument-count invariant; and a callback for result
handling, which adds an ordering rule that neither caller needs.

## Code that monk did not compile

C callees expect more of a narrow argument than a monk callee does. clang reads
an `i8` or `i16` argument as extended to 32 bits by the sign of its C type, and
gcc and clang read a `_Bool` argument as 0 or 1 in its low 8 bits. A slot after
`add` can hold neither: 127 + 1 at `i8` leaves 128, and `true + true` at `i1`
leaves 2 (ADR-2026-10-30-1232).

koan types carry no sign, so an extension needs a marker. ADR-2026-11-09-1547
defines it, with M1's external declarations; semantics-m1-design.md has the
design. An integer parameter or result narrower than 32 bits may carry `sext`
or `zext`. The marker is optional, and frontends set it to match the C ABI. The
backend extends a marked argument at the call and a marked result at the
return, and nothing unmarked. An `i1` marked `zext` is a C `_Bool`. With no
marker, neither side may rely on the upper bits.

The backend extends at every marker since #51's stage 5, which lets monk
code call C through external declarations: a caller extends each marked
fixed argument, whether the callee is a declaration, a local definition or
the entry function that the executable's wrapper calls, and a function
extends each marked result at its `ret`. Monk code still reads only the
low `N` bits of a value, so no monk callee relies on the extension.

C defines only bits 0 to 7 of a `_Bool` result: bit 0 is the value, and bits 1
to 7 are zero. So code that calls a C function may rely only on bit 0 of an
unmarked `i1` result, and a caller that needs a C `_Bool`, 0 or 1 in `%al`,
relies on the `zext` marker.
