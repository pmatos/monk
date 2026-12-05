"""Globals and addresses: the data of a module's globals, `globaladdr`
(`dialects/core/global_addr.mojo` in `monk_ir`;
`docs/decisions/x86-64-backend-lowering-memory.md#globals`) and
`funcaddr` (`dialects/core/func_addr.mojo`).

Each global of the module's own table is a symbol of the object file,
as a function is, with `abi.symbol`'s spelling: global when the global
is `export`, local otherwise. A constant global goes to `.rodata`, so a
store to it faults, a global whose initializer gives only zeros to
`.bss`, and any other to `.data`, aligned to its alignment. Its
initializer's units are bytes. An `addr(@s, K)` piece for a global or
defined function emits the relocation `.quad s+K`, and one for an
external declaration names the declaration's C symbol instead (the
human's ruling of 2026-12-05 on #182), as `funcaddr` does. Its addend
wraps at 64 bits as `ptradd` does, and the units past the initializer
are zeros (#49 Q1). A scripted test build sends a declaration's direct
calls to the observer's stubs, so it reports a global whose initializer
names a declaration, as it reports `funcaddr` of one (#178). A nested module's globals are left out with its functions.

`globaladdr @g` is `leaq g(%rip)`, as is `funcaddr @f` of a definition.
`funcaddr @f` of an external declaration loads `f@GOTPCREL(%rip)` by its C
symbol
(`docs/decisions/x86-64-backend-abi.md#indirect-calls-to-external-declarations`).
A scripted test build sends a declaration's direct calls to the
observer's stubs, so it reports `funcaddr` of a declaration rather than
give the C function's address (#178).
Validation makes `@g` a global of the
op's own table, of the result's memory, and the driver reports the
result where it is defined unless the backend realises that memory, so
every global that an op names is placed here.

A global of a memory that the backend does not realise is reported at
the global, as is one that holds a pointer of such a memory. The small
code model that `leaq` and calls relative to `%rip` assume keeps code
and data within 2 GiB, so the globals, each with its alignment's
padding, take at most 2^30 bytes, and the global past that is reported.

A module with globals also gets the table `__funk_globals`, from which
the runtime reports each global's address and units when the
executable runs with `--memory`
(`docs/decisions/x86-64-backend-executable.md#reporting-memory`). It
is in the module's file because a global that is not `export` is a
local symbol there. It is a hidden global symbol, and the entry file
refers to it weakly, so a module without globals defines no data and
reports an empty list.
"""

from monk_ir.ir.attr import SYM
from monk_ir.ir.body import Op
from monk_ir.ir.globals import EXPORTED, Global, InitPiece
from monk_ir.ir.module import Module, SymbolTable
from monk_ir.text.chars import print_symbol
from monk_ir.verify.diagnostic import Diagnostic

from monk_x86_64.abi.abi import c_symbol, symbol
from monk_x86_64.asm import Asm, Reg
from monk_x86_64.lower.call import declared_symbol, unnamed
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.lower.realise import realised

comptime LIMIT: UInt64 = 1 << 30
"""The most bytes that a module's globals take, their padding included."""

comptime PER_LINE = 16
"""How many units go on one `.byte` line."""


def lowering(name: String) -> Optional[Lower]:
    """`globaladdr` and `funcaddr`, which `symbol_addr` lowers."""
    if name == "globaladdr" or name == "funcaddr":
        return symbol_addr
    return None


def symbol_addr(mut cx: Cx, op: Op) raises Unlowered:
    """The address of a global or a definition, relative to `%rip`, or of
    an external declaration, from its GOT entry."""
    if (
        len(op.attrs) != 1
        or op.attrs[0].kind() != SYM
        or len(op.operands) != 0
        or len(op.results) != 1
    ):
        raise Unlowered.why(
            String(op.name, " takes a symbol and defines a pointer")
        )
    var name = op.attrs[0].text()
    ref p = op.results[0]
    _ = cx.width(p.name)
    var target = cx.callees[].get(name)
    if op.name == "funcaddr" and not target:
        raise Unlowered.why(
            String(
                "funcaddr names no definition or external declaration ",
                print_symbol(name),
            )
        )
    if op.name == "funcaddr" and not target.value().index and cx.scripted:
        raise Unlowered.why(
            String(
                "a scripted build does not take the address of external",
                " declaration ",
                print_symbol(name),
                ": its calls go to the observer's stubs",
            )
        )
    if op.name == "funcaddr" and not target.value().index:
        cx.asm.ins(
            "movq", String(declared_symbol(name), "@GOTPCREL(%rip), %rax")
        )
    else:
        cx.asm.ins("leaq", String(symbol(name), "(%rip), %rax"))
    cx.store(p.name, Reg.Rax)


def data(
    m: Module, mut asm: Asm, mut out: List[Diagnostic], scripted: Bool = False
):
    """Appends the data of each global of `m`'s own table to `asm`, in the
    table's order, or reports at the global each one that the backend
    cannot place, in a scripted test build when `scripted` holds."""
    var table = m.symbols()
    var total: UInt64 = 0
    var placed = List[Global]()
    for item in m.items:
        match item:
            case .global_(g):
                var why = memory_why(m, g.memory)
                for piece in g.init:
                    match piece:
                        case .addr(a):
                            var target = table.global_(a.sym)
                            var memory: UInt64 = 0
                            if target:
                                memory = target.value().memory
                            elif a.sym not in table.funcs:
                                if a.sym not in table.externs:
                                    continue
                                var d = declaration_why(a.sym, scripted)
                                if d and not why:
                                    why = d
                            var e = memory_why(m, memory)
                            if e and not why:
                                why = String(
                                    "addr(",
                                    print_symbol(a.sym),
                                    ") holds a pointer of memory ",
                                    memory,
                                    ": ",
                                    e.value(),
                                )
                        case _:
                            pass
                var padding: UInt64 = 0
                if g.align > 0:
                    padding = g.align - 1
                var taken: Optional[UInt64] = None
                if g.size <= UInt64.max - padding:
                    var b = g.size + padding
                    if total <= UInt64.max - b and total + b <= LIMIT:
                        taken = total + b
                if why:
                    out.append(Diagnostic.at_func(g.name, why.value()))
                elif not taken:
                    out.append(
                        Diagnostic.at_func(
                            g.name,
                            String(
                                "the x86-64 backend places at most 2^30 bytes",
                                " of globals, their alignment's padding",
                                " included, and ",
                                print_symbol(g.name),
                                " takes ",
                                g.size,
                                " more and up to ",
                                padding,
                                " of padding, past the ",
                                total,
                                " already placed",
                            ),
                        )
                    )
                else:
                    total = taken.value()
                    global_(asm, g, table)
                    placed.append(g.copy())
            case _:
                pass
    if len(placed) > 0:
        report_table(asm, placed)


def report_table(mut asm: Asm, globals: List[Global]):
    """The table `__funk_globals`: the number of globals, then for each its
    report's text up to its address, that text's length, its address and
    its size, then the texts."""
    asm.directive(".section\t.rodata")
    asm.directive(".p2align\t3")
    asm.directive(".globl\t__funk_globals")
    asm.directive(".hidden\t__funk_globals")
    asm.directive(".type\t__funk_globals, @object")
    asm.label("__funk_globals")
    asm.directive(String(".quad\t", len(globals)))
    var texts = List[String]()
    for i in range(len(globals)):
        texts.append(report_text(i, globals[i]))
    for i in range(len(globals)):
        asm.directive(
            String(
                ".quad\t.Lfunk_global_text",
                i,
                ", ",
                texts[i].byte_length(),
                ", ",
                symbol(globals[i].name),
                ", ",
                globals[i].size,
            )
        )
    for i in range(len(texts)):
        asm.label(String(".Lfunk_global_text", i))
        var bytes = texts[i].as_bytes()
        var line = String()
        for k in range(len(bytes)):
            if k % PER_LINE != 0:
                line += ", "
            line += String(Int(bytes[k]))
            if k % PER_LINE == PER_LINE - 1 or k == len(bytes) - 1:
                asm.directive(String(".byte\t", line))
                line = String()


def report_text(i: Int, g: Global) -> String:
    """The JSON text that goes before the address of the `i`-th global `g`
    in the memory report: a comma after the first, then
    `{"global":"NAME","memory":N,"address":"`."""
    var comma = "" if i == 0 else ","
    var name = json_escape(print_symbol(g.name))
    return String(
        comma,
        '{"global":"',
        name,
        '","memory":',
        g.memory,
        ',"address":"',
    )


def json_escape(text: String) -> String:
    """`text` as the inside of a JSON string."""
    var out = String()
    var digits = "0123456789abcdef"
    for c in text.codepoint_slices():
        if c == '"':
            out += '\\"'
        elif c == "\\":
            out += "\\\\"
        elif c.byte_length() == 1 and c.as_bytes()[0] < 0x20:
            var b = Int(c.as_bytes()[0])
            out += "\\u00"
            out += String(digits[byte=b >> 4])
            out += String(digits[byte=b & 15])
        else:
            out += c
    return out^


def memory_why(m: Module, n: UInt64) -> Optional[String]:
    """Why the backend does not realise memory `n`, if it does not."""
    if n > UInt64(UInt32.max):
        return String("memory ", n, ", which the layout cannot declare")
    try:
        _ = realised(m.layout, UInt32(n))
    except e:
        return String(e)
    return None


def all_zero(g: Global) -> Bool:
    """Whether every unit of `g`'s initializer is 0."""
    for p in g.init:
        match p:
            case .units(us):
                for u in us:
                    if u.text != "0":
                        return False
            case .zeros(_):
                pass
            case .addr(_):
                return False
    return True


def declaration_why(name: String, scripted: Bool) -> Optional[String]:
    """Why an initializer cannot hold the address of the external
    declaration `name`, if it cannot."""
    if scripted:
        return String(
            "a scripted build does not take the address of external",
            " declaration ",
            print_symbol(name),
            ": its calls go to the observer's stubs",
        )
    if not c_symbol(name):
        return unnamed(name)
    return None


def target_symbol(table: SymbolTable, name: String) -> String:
    """The symbol that an initializer's address of `name` refers to: a
    global's or a defined function's own, or a declaration's C symbol."""
    if name in table.globals or name in table.funcs:
        return symbol(name)
    var c = c_symbol(name)
    if c:
        return c.value()
    return symbol(name)


def global_(mut asm: Asm, g: Global, table: SymbolTable):
    """The data of `g`, which the backend can place, as an item of
    `table`."""
    var sym = symbol(g.name)
    asm.comment(String("global ", print_symbol(g.name)))
    var zero = all_zero(g)
    var section: String
    if g.constant:
        section = ".section\t.rodata"
    elif zero:
        section = ".bss"
    else:
        section = ".data"
    asm.directive(section)
    if g.linkage == EXPORTED:
        asm.directive(String(".globl\t", sym))
    asm.directive(String(".type\t", sym, ", @object"))
    asm.directive(String(".balign\t", g.align))
    asm.label(sym)
    var placed: UInt64 = 0
    if not zero or g.constant:
        for piece in g.init:
            placed += emit(asm, piece, table)
    # `as` warns on a count of 0, and a build fails on any warning.
    if g.size > placed:
        asm.directive(String(".zero\t", g.size - placed))
    asm.directive(String(".size\t", sym, ", ", g.size))


def emit(mut asm: Asm, piece: InitPiece, table: SymbolTable) -> UInt64:
    """Writes `piece`, an initializer's piece of a global of `table`, and
    returns how many bytes it takes."""
    match piece:
        case .units(us):
            var line = String()
            for k in range(len(us)):
                if k % PER_LINE != 0:
                    line += ", "
                line += us[k].text
                if k % PER_LINE == PER_LINE - 1 or k == len(us) - 1:
                    asm.directive(String(".byte\t", line))
                    line = String()
            return UInt64(len(us))
        case .zeros(n):
            if n == 0:
                return 0
            asm.directive(String(".zero\t", n))
            return n
        case .addr(a):
            asm.directive(
                String(".quad\t", target_symbol(table, a.sym), "+", a.offset)
            )
            return 8
