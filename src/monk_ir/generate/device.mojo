"""A runnable GPU work-item in a generated module. The expected coordinates
come from the sidecar's work-item, independently of koan-ref's GPU queries.
The item stores one coordinate in work-group memory allocated by a callee
and reads it back after that callee returns."""

from monk_ir.dialects import gpu
from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.program import Expect, Run
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.layout import LITTLE, MemLayout
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Item, Module, NestedModule

comptime DEVICE = "device"
comptime KERNEL = "coordinates"


@fieldwise_init
struct WorkItem(Copyable, Equatable, Movable):
    var id: Array[UInt32, 3]
    var group_id: Array[UInt32, 3]
    var group_size: Array[UInt32, 3]
    var num_groups: Array[UInt32, 3]

    def toml(self) -> String:
        return String(
            "{ id = ",
            triple(self.id),
            ", group_id = ",
            triple(self.group_id),
            ", group_size = ",
            triple(self.group_size),
            ", num_groups = ",
            triple(self.num_groups),
            " }",
        )


def triple(xs: Array[UInt32, 3]) -> String:
    return String("[", xs[0], ", ", xs[1], ", ", xs[2], "]")


def coordinates(mut rng: Rng, low: UInt32) -> Array[UInt32, 3]:
    """Distinct ranges make a wrong dimension or a wrong query observable."""
    return [
        low + UInt32(rng.below(8)),
        low + 8 + UInt32(rng.below(8)),
        low + 16 + UInt32(rng.below(8)),
    ]


def add(mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef):
    var work = WorkItem(
        coordinates(rng, 1),
        coordinates(rng, 33),
        coordinates(rng, 65),
        coordinates(rng, 97),
    )
    var device = NestedModule(DEVICE)
    device.dialects.append(gpu.NAME)
    var workgroup_buffer = (
        Op(gpu.WORK_GROUP_ALLOCA, loc)
        .attr(Attr.word("i32"))
        .result("p", ptr_type(3))
    )
    var buffer = (
        Func("buffer")
        .result(ptr_type(3))
        .block(
            Block("entry").op(workgroup_buffer^).op(Op("ret", loc).operand("p"))
        )
    )
    device.items.append(Item.func(buffer^))
    var kernel = Func(KERNEL)
    var block = Block("entry").op(
        Op("call", loc).attr(Attr.sym("buffer")).result("p", ptr_type(3))
    )
    var queries: List[Tuple[String, Array[UInt32, 3]]] = [
        ("gpu.work_item_id", work.id.copy()),
        ("gpu.work_group_id", work.group_id.copy()),
        ("gpu.work_group_size", work.group_size.copy()),
        ("gpu.num_work_groups", work.num_groups.copy()),
    ]
    var dims = gpu.dimensions()
    var expect = List[String]()
    var ret = Op("ret", loc)
    for i in range(len(queries)):
        var d = Int(rng.below(3))
        var name = String("q", i)
        block = block^.op(
            Op(queries[i][0], loc)
            .attr(Attr.word(dims[d]))
            .result(name, int_type(32))
        )
        if i == 0:
            block = block^.op(
                Op("store", loc)
                .attr(Attr.word("nonatomic"))
                .operand(name)
                .operand("p")
            )
            name = "loaded"
            block = block^.op(
                Op("load", loc)
                .attr(Attr.word("nonatomic"))
                .operand("p")
                .result(name, int_type(32))
            )
        ret = ret^.operand(name)
        kernel = kernel^.result(int_type(32))
        expect.append(String(queries[i][1][d]))
    device.items.append(Item.func(kernel^.block(block^.op(ret^))))
    module.layout.append(MemLayout(3, 8, 64, LITTLE, None, False))
    var index = module.add_nested(device^)
    module.items.append(Item.module(index))
    runs.append(
        Run(
            String("@", DEVICE, "::@", KERNEL),
            List[String](),
            30,
            Expect.values(expect^),
            False,
            work^,
        )
    )
