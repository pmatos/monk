"""The entry point of an executable that `monk build` links
(`docs/decisions/x86-64-backend-executable.md#running-one-function`).

It is one assembly file: the fixed runtime in `runtime.s` and `values.s`,
which parses arguments and prints results at every width
(`docs/decisions/x86-64-backend-executable.md#the-entry-file-and-its-runtime`),
then what this module writes for the module being built. That is a wrapper
for each function, which parses the function's arguments, calls it by the
System V convention and prints each of its results, in order
(ADR-2026-10-30-1232), and the table `__funk_functions`, which gives each
function's name as koan writes it (`@f`, `@"a b"`), its number of
parameters, its wrapper, the bytes of stack that a run of it needs with
every call it makes (`lower/stack.mojo`), and whether it is unbounded:
recursive, or with an `alloca` that may run more than once per call.
The runtime finds a function in the table by the name on the command line,
reserves that stack, or for an unbounded function up to the process's
stack limit (`ulimit -s`), and calls the wrapper on it
(`docs/decisions/x86-64-backend-executable.md#the-runs-stack`). The
runtime is funk's, byte for byte, so its symbols keep funk's `__funk`
prefix.
"""

from monk_ir.dialects.core.types import PTR_KIND, core_type
from monk_ir.ir.attr import Type
from monk_ir.ir.globals import EXPORTED
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol
from monk_ir.verify.diagnostic import Diagnostic

from monk_x86_64.abi import abi
from monk_x86_64.abi.abi import Arg
from monk_x86_64.abi.results import Area, Layout
from monk_x86_64.asm import NO_EXEC_STACK, Asm, Mem, Reg
from monk_x86_64.entry.memory_s import MEMORY_S
from monk_x86_64.entry.runtime_s import RUNTIME_S
from monk_x86_64.entry.values_s import VALUES_S
from monk_x86_64.frame import PAGE, displacement, epilogue, prologue, size_for
from monk_x86_64.abi.arg import probe_down, realign
from monk_x86_64.abi.returned import returned, store_back
from monk_x86_64.lower.byvalue import memory_of
from monk_x86_64.lower.callee import Layouts, Markers, address_taken, markers
from monk_x86_64.lower.callee import param_extensions
from monk_x86_64.lower.cx import at
from monk_x86_64.lower.module import funcs
from monk_x86_64.lower.scripted import stub_address
from monk_x86_64.lower.stack import Need, saturating_add, unsigned_abs
from monk_x86_64.width import PAIR, Class, Ext, check, class_of, extend

comptime LIBC = "\t.set\t.Lfunk_libc, 1\n"
"""The line that goes before the entry's assembly when the program links
with the C library: it turns on the runtime's `.ifdef .Lfunk_libc`
parts, which flush the C library's streams and leave through its `exit`
(`docs/decisions/x86-64-backend.md#linking-with-the-host-c-library`).
Without it the runtime assembles as it always has."""

comptime RUNTIME_STACK: UInt64 = 16 * 1024
"""The stack that the runtime's routines need below a wrapper, with room to
spare: the deepest of them uses less than 256 bytes, or, with the C
library, what its `fflush(NULL)` needs when a long values line flushes
the runtime's buffer."""

comptime MOST_STACK: UInt64 = 1 << 62
"""The largest figure in the table: no machine can map more, and the
runtime adds a guard page to it without overflow."""


def runtime() -> String:
    """The runtime: the entry point `__funk_start` and the routines that the
    wrappers call, among them those that read arguments and print results
    at every width, `i128` included, in `values.s`, and the report of the
    module's globals that `--memory` asks for, in `memory.s`."""
    return String(RUNTIME_S, VALUES_S, MEMORY_S)


def generate(
    m: Module,
    needs: List[Need],
    mut bindings: String,
    observer_end: Bool = False,
    provenance: Bool = False,
    scripted: Bool = False,
) raises List[Diagnostic] -> String:
    """The entry point's assembly for `m`, with the complete stack needs
    that lowering computed for its functions, in the same order. A function
    whose results the wrappers cannot print is reported."""
    var asm = Asm()
    asm.raw(runtime())
    asm.directive(".text")
    var out = List[Diagnostic]()
    var stacks = List[Tuple[UInt64, Int]]()
    var all = funcs(m)
    var layouts = Layouts(m)
    for i in range(min(len(all), len(needs))):
        try:
            ref f = all[i]
            var target = abi.symbol(f.name)
            if f.linkage != EXPORTED:
                var entry_name = String("__funk_cli_target_", i)
                bindings.write(
                    "\t.globl\t",
                    entry_name,
                    "\n\t.hidden\t",
                    entry_name,
                    "\n\t.set\t",
                    entry_name,
                    ", ",
                    target,
                    "\n",
                )
                target = entry_name^
            var stack = wrapper(
                asm,
                i,
                f,
                target,
                needs[i].bytes,
                observer_end,
                provenance,
                markers(
                    f.params,
                    f.param_attrs,
                    len(f.results),
                    f.result_attrs,
                    layouts,
                ),
            )
            stacks.append(
                (stack, 1 if needs[i].unbounded or observer_end else 0)
            )
        except d:
            out.append(d^)
    if len(out) > 0:
        raise out^
    asm.directive(".section\t.rodata")
    asm.directive(".p2align\t3")
    asm.label("__funk_functions")
    asm.directive(String(".quad\t", len(all)))
    var names = List[String](capacity=len(all))
    for f in all:
        names.append(print_symbol(f.name))
    for i in range(min(len(all), len(stacks))):
        asm.directive(
            String(
                ".quad\t.Lname",
                i,
                ", ",
                names[i].byte_length(),
                ", ",
                len(all[i].params),
                ", __funk_entry_",
                i,
                ", ",
                stacks[i][0],
                ", ",
                stacks[i][1],
            )
        )
    for i in range(len(names)):
        asm.label(String(".Lname", i))
        var bytes = names[i].as_bytes()
        var start = 0
        while start < len(bytes):
            var line = String(".byte\t")
            for k in range(start, min(start + 16, len(bytes))):
                if k > start:
                    line += ", "
                line += String(bytes[k])
            asm.directive(line)
            start += 16
    # An absolute relocation in the executable makes the linker give each
    # declaration whose address the module takes its canonical PLT address,
    # so that the module's GOT load and C code see the same pointer. In a
    # scripted build that address is the observer's stub.
    var taken = address_taken(m)
    asm.directive(".p2align\t3")
    for item in m.items:
        match item:
            case .extern_(e):
                var c = abi.c_symbol(e.name)
                if e.name in taken and scripted:
                    var stub = stub_address(e.name, e.variadic)
                    asm.directive(String(".quad\t", stub))
                elif e.name in taken and c:
                    asm.directive(String(".quad\t", c.value()))
            case _:
                pass
    asm.raw(NO_EXEC_STACK)
    return asm^.finish()


def wrapper(
    mut asm: Asm,
    i: Int,
    f: Func,
    target: String,
    need: UInt64,
    observer_end: Bool = False,
    provenance: Bool = False,
    marked: Markers = Markers(),
) raises Diagnostic -> UInt64:
    """The wrapper `__funk_entry_I` of the `i`-th function `f`, a run of
    which needs `need` bytes below its return address, and the bytes of
    stack that the wrapper needs to run it.

    Lowering has already reported each parameter and each value whose width
    the backend does not lower. The wrapper checks the signature again
    because a function that never reaches a `ret`, which branches allow,
    must still have results it can print.

    Its frame holds a slot per eightbyte of an argument, two for an
    `i128`, which after the call holds an eightbyte of a result instead,
    and more slots when the results take more eightbytes than the
    arguments. When the results go in memory it also holds the slot for the
    result area's address and, at its bottom, the area
    (ADR-2026-10-30-1232).

    `marked` gives the function's aggregates that pass by value. A `byval`
    argument is the address on the command line, whose aggregate the call
    copies. For an `sret` result the wrapper makes the memory below its
    frame before the call, as a run that starts at the function does
    (#53, Q1 A), keeps its address in a slot of its own, and prints that
    address. A slot keeps `%rsp` when a `byval` aggregate on the stack
    needs more than 16-byte alignment. A build that tracks provenance
    registers the `sret` memory as a stack object that lives for the
    whole run and names it in the call's packet."""
    var entry: Optional[Int] = None
    if len(f.body.blocks) > 0:
        entry = 0
    var param_types = List[Type](capacity=len(f.params))
    for d in f.params:
        param_types.append(d.ty.copy())
    var params: List[UInt32]
    var results: List[UInt32]
    var layout: Layout
    try:
        params = widths(param_types)
        results = widths(f.results)
        layout = Layout.of_types(f.results)
    except e:
        raise at(f, entry, None, String(e))
    var too_many = "the function has more values than a wrapper's frame holds"
    var arg_slots = slots(param_types)
    var out_slots = slots(f.results)
    if not arg_slots or not out_slots:
        raise at(f, entry, None, too_many)
    var args = arg_slots.value()[0].copy()
    var extensions = param_extensions(f.params, f.param_attrs)
    for j in range(len(extensions)):
        args[j].extension = extensions[j]
    if marked.problem:
        raise at(f, entry, None, marked.problem.value())
    var realigns = False
    for j in range(min(len(args), len(marked.byval))):
        args[j].by = marked.byval[j].copy()
        if marked.byval[j] and marked.byval[j].value().align > 16:
            realigns = True
    var outs = out_slots.value()[0].copy()
    var values = max(arg_slots.value()[1], out_slots.value()[1])
    var address = values + 1
    var extra = layout.hidden_arguments()
    # The slot of the `sret` memory's address, then the one of `%rsp`.
    var sret_slot: Optional[Mem] = None
    var save: Optional[Mem] = None
    if marked.sret:
        extra += 1
        var disp = displacement(values + extra)
        if not disp:
            raise at(f, entry, None, too_many)
        sret_slot = Mem(disp.value())
    if realigns:
        extra += 1
        var disp = displacement(values + extra)
        if not disp:
            raise at(f, entry, None, too_many)
        save = Mem(disp.value())
    var base = size_for(values + extra)
    if not base or Int(base.value()) + Int(layout.area()) > Int(Int32.max):
        raise at(f, entry, None, too_many)
    var size = base.value() + layout.area()
    var area: Optional[Area] = None
    if layout.in_memory():
        var disp = displacement(address)
        if not disp:
            raise at(f, entry, None, too_many)
        area = Area(Mem(disp.value()), Mem(-size))
    asm.directive(".p2align\t4")
    asm.label(String("__funk_entry_", i))
    asm.comment(print_symbol(f.name))
    prologue(asm, size)
    for j in range(min(len(params), len(args))):
        asm.ins("movl", String("$", j, ", %edi"))
        asm.ins("movl", String("$", params[j], ", %esi"))
        asm.ins("call", "__funk_rt_arg")
        asm.ins("movq", String("%rax, ", args[j].slot))
        if args[j].class_ == Class.Pair:
            asm.ins("movq", String("%rdx, ", args[j].slot.high()))
    if provenance:
        # Arguments from the command line carry no provenance, and the
        # world answers the run's first function in no frame of the run's.
        asm.ins("xorl", "%edi, %edi")
        asm.ins("call", "__monk_prov_begin")
    var passed = List[Arg](capacity=len(args) + 1)
    if area:
        passed.append(Arg(area.value().address, Class.Int))
    var slot_bytes: UInt64 = 0
    if marked.sret:
        var by = marked.sret.value().copy()
        var total = (by.size + 15) // 16 * 16
        if total > Int(Int32.max) or by.align > Int(Int32.max):
            raise at(f, entry, None, "the sret result is past 2 GiB")
        probe_down(asm, Int32(total))
        slot_bytes = UInt64(total)
        if by.align > 16:
            realign(asm, by.align)
            slot_bytes += UInt64(by.align - 16)
        asm.ins("movq", String("%rsp, ", sret_slot.value()))
        if provenance:
            # The run's first function's slot lives for the whole run: it
            # is a stack object of no frame, which no return retires.
            asm.ins("xorl", "%edi, %edi")
            asm.ins("movl", String("$", memory_of(f.results[0]), ", %esi"))
            asm.ins("movq", "%rsp, %rdx")
            asm.ins("movabsq", String("$", by.size, ", %rcx"))
            asm.ins("movabsq", String("$", by.align, ", %r8"))
            asm.ins("call", "__monk_prov_stack")
            asm.ins("movq", "%rax, %rdi")
            asm.ins("call", "__monk_prov_slot")
        if not returned(by.classes):
            passed.append(Arg(sret_slot.value(), Class.Int))
    passed.extend(args.copy())
    if area:
        layout.pass_area(asm, area.value())
    var outgoing: UInt64
    var into = List[Mem]()
    for o in outs:
        into.extend(eightbytes(o))
    try:
        outgoing = abi.call_symbol(asm, target, passed, False, None, save)
        if marked.sret:
            store_back(asm, sret_slot.value(), marked.sret.value().classes)
            asm.ins("movq", String(sret_slot.value(), ", %rax"))
            asm.ins("movq", String("%rax, ", outs[0].slot))
        else:
            layout.receive(asm, area, into)
    except e:
        raise at(f, entry, None, String(e))
    outgoing += slot_bytes
    if provenance:
        for j in range(len(outs)):
            var t = core_type(f.results[j])
            if t and t.value().kind == PTR_KIND:
                asm.ins("movl", String("$", j, ", %edi"))
                asm.ins("movq", String(outs[j].slot, ", %rsi"))
                asm.ins("call", "__monk_prov_result")
    if observer_end:
        # The C object may supply an end observer. Its optional call happens
        # after all return registers have been saved, including a void return.
        var done = String(".Lmonk_world_end_done_", i)
        asm.directive(".weak __monk_world_end")
        asm.ins("movq", "__monk_world_end@GOTPCREL(%rip), %r11")
        asm.ins("testq", "%r11, %r11")
        asm.ins("jz", done)
        asm.ins("call", "*%r11")
        asm.label(done)
    if provenance:
        asm.ins("call", "__monk_prov_end")
    # `__funk_rt_value` reads the high half of an `i128` from `%rdx`.
    for j in range(min(len(results), len(outs))):
        var w = results[j]
        asm.ins("movq", String(outs[j].slot, ", ", Reg.Rdi.q()))
        if w == PAIR:
            asm.ins("movq", String(outs[j].slot.high(), ", ", Reg.Rdx.q()))
        else:
            extend(asm, Ext.Sign, w, Reg.Rdi)
        asm.ins("movl", String("$", w, ", %esi"))
        asm.ins("call", "__funk_rt_value")
    epilogue(asm)
    return stack_need(need, size, outgoing)


def slots(types: List[Type]) -> Optional[Tuple[List[Arg], Int]]:
    """The slots in a wrapper's frame of values of `types`, from
    `-8(%rbp)` down, and how many slots they take: two for an `i128`, its
    low half below, as in a function's frame
    (`docs/decisions/x86-64-backend-lowering.md#lowering-i128`). The
    arguments take these slots, and after the call the results take them
    again."""
    var used = 0
    var out = List[Arg](capacity=len(types))
    for t in types:
        var class_ = class_of(t)
        used += class_.words()
        var disp = displacement(used)
        if not disp:
            return None
        out.append(Arg(Mem(disp.value()), class_))
    return (out^, used)


def eightbytes(value: Arg) -> List[Mem]:
    """The slot of each eightbyte of `value`, its low half first."""
    if value.class_.words() == 2:
        return [value.slot, value.slot.high()]
    return [value.slot]


def widths(types: List[Type]) raises -> List[UInt32]:
    """The width of each of `types`, or raises why the backend does not
    lower one."""
    var out = List[UInt32](capacity=len(types))
    for t in types:
        out.append(check(t))
    return out^


def stack_need(need: UInt64, wrapper: Int32, outgoing: UInt64) -> UInt64:
    """The bytes of stack that a wrapper with a frame of `wrapper` bytes and
    `outgoing` bytes of argument space needs to call a function, a run of
    which needs `need` bytes below its return address, rounded up to a page
    and at most `MOST_STACK`. The call emitter supplies the outgoing
    space, padding included. The wrapper's frame also holds a return
    address and a saved `%rbp`."""
    var bytes = saturating_add(need, 16)
    bytes = saturating_add(bytes, unsigned_abs(wrapper))
    bytes = saturating_add(bytes, outgoing)
    bytes = saturating_add(bytes, RUNTIME_STACK)
    bytes = min(bytes, MOST_STACK)
    var page = unsigned_abs(PAGE)
    return (bytes + page - 1) // page * page
