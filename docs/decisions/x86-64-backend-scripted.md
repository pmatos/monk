# Current decisions: the x86-64 backend, scripted test builds

This page continues [x86-64-backend.md](x86-64-backend.md). It says what
holds today for the build that the differential harness uses to run a
module against a scripted world: its observer, its pointer provenance and
its volatile instrumentation. It is the record: when this page and an ADR
disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610). How the harness judges these runs is on
[testing-and-harness-native-worlds.md](testing-and-harness-native-worlds.md).

## Scripted native test builds

The differential harness can build its executable with
`scripts/build-monk.sh --example koan_world_build BUILDER`, then run
`BUILDER SOURCE OUTPUT [OBSERVER.o [--provenance]]`. The builder uses the normal loader,
validator, register and stack placement, assembler, entry generator and
linker. It emits the usual build report. The optional observer links with
the entry and module into `OUTPUT`. The sibling `OUTPUT.o` contains the
module alone so the harness can inspect its functions and data. A linked
observer may define `void __monk_world_end(void)`. The entry wrapper calls
it once after saving all results and before printing them, including on a
void return. This lets the observer snapshot escaped memory at return.

Calls to a declaration in this build target `__monk_world_call_` followed
by the lowercase hex bytes of the UTF-8 Koan name. For example, a test
declaring `@malloc` calls `__monk_world_call_6d616c6c6f63`. Its observer can
allocate host memory with libc's own `malloc`. Calls to defined functions
use their normal symbols. A variadic declaration adds `_v` and the UTF-8
hex of its actual extra type spellings, joined by commas. With no extras
the suffix is just `_v`. Each C stub can use the prototype of the call
site. A declaration's address is its stub's. A variadic one's is
`__monk_world_addr_` and its hex name, a trap: a `call_indirect` that
reaches it calls the `_v` stub for its own extra types (#178). The
observer object can use the host C library.

With `--provenance`, each pointer value also carries an identity word, which
the build passes to the observer's `__monk_prov_*` routines at each op,
copy and call. `lower/provenance.mojo` documents them (#46).

### Tail calls

A proper tail call hands its caller's call packet to its callee (#54).
Before it places the arguments, it calls `__monk_prov_end` and
`__monk_prov_begin`, then `__monk_prov_arg` for each pointer it passes, at
its index among the callee's parameters. The callee's `__monk_prov_in`
reads them, and its return's `__monk_prov_out` fills the packet that the
caller's caller, which opened the original, reads with
`__monk_prov_result` and then ends. Every packet still ends once, and the
observer needs no routine of its own for a tail call. A build that
observes memory then calls `__monk_world_leave`, as a return does, so the
caller's stack objects retire before the callee runs: the callee's frame
has the same `%rbp`, and a tail call releases its caller's frame. The
scripted harness worlds build with `--provenance`, so this is what lets a
world program contain a tail call (`tests/koan/canonical/tail-call-world.koan`).

Rejected: keeping the caller's packet and leaving the callee to read the
caller's arguments, which numbers them by the caller's parameters and
keeps a dropped argument alive; a new `__monk_prov_tail` routine, which
does what the two existing calls do; and refusing the op in a scripted
build, which kept tail calls out of every world test.

## Volatile memory access

Ordinary compilation emits each target load or store once, including the two
eightbyte moves for an i128. In the scripted test executable two local ELF
labels, `__monk_volatile_<f>_<i>_begin` and `_end`, bound those instructions.
`f` is the function's position in the module's lowering order, and `i`
is the site's number in the function's local-label counter, which grows in
emission order and is unique within the function. Every move between the
labels addresses `(%rcx)` or `8(%rcx)`, so `%rcx` holds the target address at
`_begin`. An absolute symbol, `__monk_volatile_<f>_<i>_access`, is 256 for a
store plus the bytes that the site accesses. The harness's tracer reads the
three symbols to watch the moves before they run.

After `_end`, the build calls the observer:

```c
struct monk_volatile_site {
    uint64_t function, index;          /* f and i */
    uint32_t operation, memory;        /* 1 for a store; the memory number */
    uint32_t type, a, b, reserved;     /* 0 iN (a = N), 1 float (a, b = exponent
                                          and mantissa bits), 2 ptr (a = memory) */
    uint64_t location, value;          /* provenance companions, or 0 */
};                                     /* 56 bytes */
unsigned __int128 __monk_world_volatile(struct monk_volatile_site *site,
                                        const void *address, uint64_t lo, uint64_t hi);
```

`lo` and `hi` are the bits that the moves transferred. A load takes its
answer from the result, after the physical read; like every value, it may
hold any bits above its type's width. A store deposits its operand before the
call. A `--provenance` build sets `location` to the companion of the address
and, for a stored pointer, `value` to the stored pointer's companion. For a
loaded pointer, the observer writes the result's companion into `value`,
which the build copies to the result. An ordinary scripted build passes
zeros. The call is a strong reference: a build that links an observer
without `__monk_world_volatile` and has a volatile access does not link.

An instrumented alloca calls the weak
`void __monk_world_stack(uintptr_t frame, uint32_t memory, uintptr_t address,
uint64_t size, uint64_t alignment)`, which registers its logical size,
alignment and real address against the current frame. The return calls the
weak `void __monk_world_leave(uintptr_t frame)`, which retires that
activation before the result registers are loaded. Each observer call is a
call to C, so it counts toward the function's foreign stack, as a call to a
declaration does, and leaves the function's stack need unbounded in the test
executable. The [ruling on #50](https://github.com/pmatos/monk/issues/50#issuecomment-7379258253)
sets the native observation direction, and the human's ruling of
2026-12-04 sets its means: x86-64 hardware watchpoints through ptrace, which
[testing-and-harness-native-worlds.md](testing-and-harness-native-worlds.md)
describes.
