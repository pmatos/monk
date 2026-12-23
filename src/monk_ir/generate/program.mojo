"""Programs that the differential harness runs (pmatos/funk#165): the port of funk's
`generate/program.rs`.

A program is a module of `Widths.BACKEND`, so `monk build` accepts it, with
the runs to make of it: argument vectors for each of its functions, often at
the boundary values of their types. Its functions come from the generator of
random valid modules, so they loop, join, call and recurse, and some of them
hit UB or never end. Its bounded functions (`bounded.mojo`) loop and recurse
for many steps and then end.

Some bounded functions are built to stay defined, and their runs must
neither hit UB nor run out of fuel: the generator is a second opinion on
`koan-ref` there. `planted.mojo` adds functions that must end one way, and
`floats.mojo` float functions at `f32` and `f64`, whose NaN results the
harness judges on the NaNs that `koan-ref` tries (pmatos/funk#219).
`memory.mojo` adds an always-defined run of integer and pointer stack accesses (#47),
`memops.mojo` one of `memcpy`, `memmove` and `memset` on a stack buffer,
`exposure.mojo` one that turns a stack address into an integer and back,
`convert.mojo` conversions between floats and integers, `flags.mojo` a
float op with fast-math flags, `func_table.mojo` one that calls
functions through a stack table of their addresses, and `aggregates.mojo`
one that passes aggregates by value and gets one as an `sret` result.
"""

from monk_ir.dialects.core.types import int_width
from monk_ir.generate.bounded import SAFE_PREFIX, add
from monk_ir.generate import aggregates, convert, device, exposure, flags
from monk_ir.generate import func_table, global_fields, memops
from monk_ir.generate.device import WorkItem
from monk_ir.generate.draw import Widths
from monk_ir.generate.floats import FLOAT_PREFIX, MAX_FLOAT_RESULTS, MAX_NAN_OPS
from monk_ir.generate.floats import function as float_function
from monk_ir.generate.memory import function as memory_function
from monk_ir.generate.planted import FuncRun, spin, ub_and_near_miss
from monk_ir.generate.rng import Rng
from monk_ir.generate.valid import module_of
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol

comptime FUEL: UInt64 = 20_000
"""The fuel of a run that may return. Enough for every run that returns to
do so in the common case, and small enough that a loop that never ends is
cheap."""

comptime SAFE_FUEL: UInt64 = 1_000_000
"""The fuel of a run built to stay defined: more than its loops and calls
can take."""


__union Expect(Copyable, Equatable, Movable):
    """How a planted run must end."""

    case ub()
    """In UB."""
    case fuel_exhausted()
    """Out of fuel."""
    case values(List[String])
    """With these values, each a constant or `poison`."""


struct Run(Copyable, Equatable, Movable):
    """One run of a function of a program."""

    var func: String
    """The function's symbol, as text writes it."""
    var args: List[String]
    """One argument per parameter, spelled as a constant of its type."""
    var fuel: UInt64
    """The run's fuel."""
    var expect: Optional[Expect]
    """How the run must end, when it was planted to."""
    var defined: Bool
    """Built to stay defined: UB, poison or running out of fuel is a
    failure."""

    var work_item: Optional[WorkItem]
    """The device coordinates of a nested kernel run."""
    var world: String
    """The script of the world that answers the run's events, or empty."""

    def __init__(
        out self,
        var func: String,
        var args: List[String],
        fuel: UInt64,
        var expect: Optional[Expect],
        defined: Bool,
        var work_item: Optional[WorkItem] = None,
        var world: String = "",
    ):
        self.func = func^
        self.args = args^
        self.fuel = fuel
        self.expect = expect^
        self.defined = defined
        self.work_item = work_item^
        self.world = world^


@fieldwise_init
struct Program(Copyable, Movable):
    """A module and the runs to make of it."""

    var module: Module
    """The module."""
    var runs: List[Run]
    """The runs to make of it."""

    def sidecar(self) -> String:
        """The runs, in the format of a test sidecar of the corpus."""
        return sidecar_of(self.runs)


def sidecar_of(runs: List[Run]) -> String:
    """`runs`, in the format of a test sidecar of the corpus."""
    var out = String("tests = [\n")
    for r in runs:
        var args = List[String]()
        for a in r.args:
            args.append(toml_string(a))
        out += String(
            "  { func = ",
            toml_string(r.func),
            ", args = [",
            String(", ").join(args),
            "], fuel = ",
            r.fuel,
        )
        if r.expect:
            match r.expect.value():
                case .ub():
                    out += ', expect = "ub"'
                case .fuel_exhausted():
                    out += ', expect = "fuel-exhausted"'
                case .values(vs):
                    var shown = List[String]()
                    for v in vs:
                        shown.append(toml_string(v))
                    out += String(", expect = [", String(", ").join(shown), "]")
        if r.world:
            out += String(", world = ", toml_string(r.world))
        if r.work_item:
            out += String(", work_item = ", r.work_item.value().toml())
        if r.defined:
            out += ", defined = true"
        out += " },\n"
    out += "]\n"
    return out^


def hex_digits(n: UInt32, count: Int) -> String:
    """`n` in `count` lower-case hexadecimal digits, with leading zeros."""
    var digits = "0123456789abcdef".as_bytes()
    var out = List[Byte]()
    for k in range(count - 1, -1, -1):
        out.append(digits[Int((n >> UInt32(4 * k)) & 15)])
    return String(from_utf8_lossy=out)


def toml_string(s: String) -> String:
    """A TOML basic string that holds `s`."""
    var out = String('"')
    for cp in s.codepoints():
        var c = cp.to_u32()
        if c == 34:
            out += '\\"'
        elif c == 92:
            out += "\\\\"
        elif c >= 32 and c <= 126:
            out += String(cp)
        elif c <= 0xFFFF:
            out += String("\\u", hex_digits(c, 4))
        else:
            out += String("\\U", hex_digits(c, 8))
    out += '"'
    return out^


def program(mut rng: Rng) -> Program:
    """A random program."""
    var module = module_of(rng, Widths.BACKEND)
    var keys = List[LocRef]()
    for e in module.locs.entries:
        keys.append(e.key)
    var safe_names = List[String]()
    module = add(rng, module^, keys, safe_names)
    var runs = List[Run]()
    for item in module.items:
        match item:
            case .func(f):
                var vectors = 1 if len(f.params) == 0 else 1 + Int(rng.below(4))
                var safe = f.name in safe_names
                var seen = List[List[String]]()
                for _ in range(vectors):
                    var args = arguments(rng, f)
                    if args in seen:
                        continue
                    seen.append(args.copy())
                    runs.append(
                        Run(
                            print_symbol(f.name),
                            args^,
                            SAFE_FUEL if safe else FUEL,
                            None,
                            safe,
                        )
                    )
            case _:
                pass
    var loc = module.locs.entries[0].key
    var planted_funcs = List[FuncRun]()
    for k in range(Int(1 + rng.below(2))):
        planted_funcs.extend(ub_and_near_miss(rng, k, loc))
    planted_funcs.extend(spin(rng, loc))
    for p in planted_funcs:
        runs.append(p.run.copy())
        module = module^.func(p.func.copy())
    for k in range(Int(1 + rng.below(2))):
        var f = float_function(rng, String(FLOAT_PREFIX, k), loc, runs)
        module = module^.func(f^)
    var memory = memory_function(rng, loc)
    runs.append(
        Run(
            print_symbol(memory.name),
            arguments(rng, memory),
            SAFE_FUEL,
            None,
            True,
        )
    )
    module = module^.func(memory^)
    memops.add(rng, module, runs, loc)
    exposure.add(rng, module, runs, loc)
    global_fields.add(rng, module, runs, loc)
    device.add(rng, module, runs, loc)
    convert.add(rng, module, runs, loc)
    flags.add(rng, module, runs, loc)
    func_table.add(rng, module, runs, loc)
    aggregates.add(rng, module, runs, loc)
    return Program(module^, runs^)


def arguments(mut rng: Rng, f: Func) -> List[String]:
    """One argument for each parameter of `f`."""
    var out = List[String]()
    for d in f.params:
        out.append(argument(rng, int_width(d.ty).value()))
    return out^


def argument(mut rng: Rng, w: UInt32) -> String:
    """A value of `iN`, often at a boundary, spelled as a constant."""
    if w == 1:
        return "true" if rng.one_in(2) else "false"
    return String(boundary_value(rng, w))


def boundary_value(mut rng: Rng, w: UInt32) -> Int128:
    """A value of `iN` for `N` from 2, read as signed, often at a
    boundary."""
    var shift = Int128(128 - Int(w))
    var low = Int128.min >> shift
    var high = ~low
    var k = rng.below(6)
    var v: Int128
    if k == 0:
        v = 0
    elif k == 1:
        v = 1
    elif k == 2:
        v = -1
    elif k == 3:
        v = low
    elif k == 4:
        v = high
    else:
        var hi = UInt128(rng.next_u64())
        var lo = UInt128(rng.next_u64())
        var bits = (hi << 64) | lo
        v = (Int128(bits) << shift) >> shift
    return v
