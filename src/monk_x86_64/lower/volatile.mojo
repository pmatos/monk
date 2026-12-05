"""The real moves inside a scripted native volatile access.

The two local ELF labels bound precisely the target memory instructions. The
harness observes their actual reads and writes independently of the observer
call. The ordinary build emits the same moves and uses no observer.
"""

from monk_ir.dialects.core.types import (
    CoreType,
    FLOAT_KIND,
    INT_KIND,
    core_type,
)
from monk_ir.ir.body import Op
from monk_x86_64.lower.cx import Cx, Unlowered


@fieldwise_init
struct Site(Copyable, Movable):
    """The descriptor of one static volatile access in its function."""

    var func: Int
    var index: Int
    var write: Bool
    var memory: UInt32
    var ty: CoreType
    var value: String
    var pointer: String

    def label(self, end: String) -> String:
        return String("__monk_volatile_", self.func, "_", self.index, "_", end)

    def bytes(self) -> Int:
        """The bytes that the site's moves access."""
        if self.ty.kind == FLOAT_KIND:
            # A sign bit, then the exponent and mantissa bits.
            return (1 + Int(self.ty.a) + Int(self.ty.b) + 7) // 8
        if self.ty.kind == INT_KIND:
            return (Int(self.ty.a) + 7) // 8
        return 8

    def access(self, mut cx: Cx):
        """An absolute symbol, 256 * write + bytes, which tells the harness's
        tracer how to watch the site's moves before they run."""
        var value = Int(self.write) * 256 + self.bytes()
        cx.asm.directive(String(".set\t", self.label("access"), ", ", value))

    def companion(self, mut cx: Cx, name: String, field: String):
        var word = cx.frame.tags.get(name)
        if word:
            cx.asm.ins("movq", String(word.value(), ", %r11"))
            cx.asm.ins("movq", String("%r11, ", field))
        else:
            cx.asm.ins("movq", String("$0, ", field))

    def report(self, mut cx: Cx):
        """Pass the register bits and descriptor to the C observer. Its
        scripted load reply uses the ordinary integer pair return ABI."""
        cx.asm.label(self.label("end"))
        cx.asm.ins("movq", "%rcx, %rsi")
        if self.ty.kind == FLOAT_KIND:
            var mov = "movd" if self.ty.a == 8 else "movq"
            var into = "%edx" if self.ty.a == 8 else "%rdx"
            cx.asm.ins(mov, String("%xmm0, ", into))
            cx.asm.ins("xorl", "%ecx, %ecx")
        else:
            if self.ty.a == 128 and self.ty.kind == INT_KIND:
                cx.asm.ins("movq", "%rdx, %rcx")
            else:
                cx.asm.ins("xorl", "%ecx, %ecx")
            # Bits above a narrow integer's width are unspecified in %rax,
            # so the observer receives only the bits the move transferred.
            if self.ty.kind == INT_KIND and self.ty.a <= 8:
                cx.asm.ins("movzbl", "%al, %eax")
            elif self.ty.kind == INT_KIND and self.ty.a == 16:
                cx.asm.ins("movzwl", "%ax, %eax")
            elif self.ty.kind == INT_KIND and self.ty.a == 32:
                cx.asm.ins("movl", "%eax, %eax")
            cx.asm.ins("movq", "%rax, %rdx")
        # A stack descriptor keeps the module's ELF object limited to its
        # own definitions. The helper links into the executable separately.
        cx.asm.ins("subq", "$64, %rsp")
        cx.asm.ins("movabsq", String("$", self.func, ", %r11"))
        cx.asm.ins("movq", "%r11, (%rsp)")
        cx.asm.ins("movabsq", String("$", self.index, ", %r11"))
        cx.asm.ins("movq", "%r11, 8(%rsp)")
        cx.asm.ins("movl", String("$", Int(self.write), ", 16(%rsp)"))
        cx.asm.ins("movl", String("$", self.memory, ", 20(%rsp)"))
        cx.asm.ins("movl", String("$", self.ty.kind, ", 24(%rsp)"))
        cx.asm.ins("movl", String("$", self.ty.a, ", 28(%rsp)"))
        cx.asm.ins("movl", String("$", self.ty.b, ", 32(%rsp)"))
        # A provenance build passes the companions of the location and of a
        # stored pointer, and takes back the companion of a loaded pointer.
        self.companion(cx, self.pointer, "40(%rsp)")
        self.companion(cx, self.value if self.write else "", "48(%rsp)")
        cx.asm.ins("movq", "%rsp, %rdi")
        cx.asm.ins("call", "__monk_world_volatile")
        var result = cx.frame.tags.get(self.value)
        if not self.write and result:
            cx.asm.ins("movq", "48(%rsp), %r11")
            cx.asm.ins("movq", String("%r11, ", result.value()))
        cx.asm.ins("addq", "$64, %rsp")
        # The C call's return address and our aligned descriptor use 72 bytes.
        cx.stack.foreign_stack = max(cx.stack.foreign_stack, UInt64(72))
        if not self.write and self.ty.kind == FLOAT_KIND:
            cx.asm.ins("movq", "%rax, %xmm0")


def move(
    mut cx: Cx,
    op: Op,
    value: String,
    pointer: String,
    write: Bool,
    mnemonic: String,
    first: String,
    second: Optional[String] = None,
) raises Unlowered:
    """Emit one scalar target access, including both halves of an i128."""
    var site: Optional[Site] = None
    var is_volatile = len(op.attrs) > 1 and op.attrs[1].is_word("volatile")
    if cx.observe_memory and is_volatile and not cx.scripted:
        raise Unlowered.why(
            "an observed volatile access needs a scripted build for its types"
        )
    if cx.observe_memory and is_volatile:
        ref types = cx.scripted.value().types
        var v = types.get(value)
        var p = types.get(pointer)
        if not v or not p:
            raise Unlowered.why("a volatile access needs its operand types")
        var t = core_type(v.value())
        var loc = core_type(p.value())
        if not t or not loc:
            raise Unlowered.why("a volatile access needs core scalar types")
        cx.locals += 1
        site = Site(
            cx.func, cx.locals, write, loc.value().a, t.value(), value, pointer
        )
        site.value().access(cx)
        cx.asm.label(site.value().label("begin"))
    cx.asm.ins(mnemonic, first)
    if second:
        cx.asm.ins(mnemonic, second.value())
    if site:
        site.value().report(cx)
