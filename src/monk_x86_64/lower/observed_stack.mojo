"""Stack region lifetime in the native build linked with a test observer."""

from monk_x86_64.lower.cx import Cx


def weak_call(mut cx: Cx, symbol: String):
    """Call the observer when linked, using the current activation's frame."""
    var done = cx.local_label()
    cx.asm.directive(String(".weak ", symbol))
    cx.asm.ins("movq", String(symbol, "@GOTPCREL(%rip), %r11"))
    cx.asm.ins("testq", "%r11, %r11")
    cx.asm.ins("jz", done)
    cx.asm.ins("movq", "%rbp, %rdi")
    cx.asm.ins("call", "*%r11")
    cx.asm.label(done)
    cx.stack.foreign_stack = max(cx.stack.foreign_stack, UInt64(8))


def register(mut cx: Cx, memory: UInt32, size: UInt64, align: UInt64):
    """Record the alloca result in RAX, after its SSA slot was filled.
    Its logical size and alignment precede native stack rounding."""
    cx.asm.ins("movl", String("$", memory, ", %esi"))
    cx.asm.ins("movq", "%rax, %rdx")
    cx.asm.ins("movabsq", String("$", Int64(size), ", %rcx"))
    cx.asm.ins("movabsq", String("$", Int64(align), ", %r8"))
    weak_call(cx, "__monk_world_stack")


def leave(mut cx: Cx):
    """Retire all stack objects in this frame before loading return registers.
    """
    weak_call(cx, "__monk_world_leave")
