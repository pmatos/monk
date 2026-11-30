from std.testing import assert_equal, assert_true, assert_false, TestSuite
from std.memory import bitcast
from std.utils import Variant


# floats: bit patterns, NaN payloads, signed zero
def test_float_bits() raises:
    var nan = bitcast[DType.float32](UInt32(0x7FC0_1234))
    assert_equal(bitcast[DType.uint32](nan), UInt32(0x7FC0_1234))
    var nz = bitcast[DType.float64](UInt64(0x8000_0000_0000_0000))
    assert_equal(bitcast[DType.uint64](nz), UInt64(0x8000_0000_0000_0000))
    var h = bitcast[DType.float16](UInt16(0x7E01))
    assert_equal(bitcast[DType.uint16](h), UInt16(0x7E01))


# sum types: an IR-like enum with payloads
@fieldwise_init
struct Const(Copyable, Movable, Writable):
    var value: Int


@fieldwise_init
struct Add(Copyable, Movable, Writable):
    var lhs: Int
    var rhs: Int


comptime Op = Variant[Const, Add]


def eval(op: Op) -> Int:
    if op.isa[Const]():
        return op[Const].value
    return op[Add].lhs + op[Add].rhs


def test_variant() raises:
    var ops: List[Op] = [Op(Const(3)), Op(Add(1, 2))]
    assert_equal(eval(ops[0]), 3)
    assert_equal(eval(ops[1]), 3)


# a registry of op specs, like funk's Box<dyn OpSpec>: function values in structs
@fieldwise_init
struct OpSpec(Copyable, Movable):
    var name: String
    var arity: Int
    var check: def(Int) thin -> Bool


def even(n: Int) -> Bool:
    return n % 2 == 0


def small(n: Int) -> Bool:
    return n < 10


def test_registry() raises:
    var reg = Dict[String, OpSpec]()
    reg["core.even"] = OpSpec("core.even", 1, even)
    reg["core.small"] = OpSpec("core.small", 1, small)
    assert_true(reg["core.even"].check(4))
    assert_false(reg["core.small"].check(40))


# Dict keeps insertion order, so output from it is deterministic
def test_dict_order() raises:
    var d = Dict[String, Int]()
    for k in ["zeta", "alpha", "mid", "beta"]:
        d[k] = 1
    var keys = String("")
    for k in d:
        keys += k + ","
    assert_equal(keys, "zeta,alpha,mid,beta,")


# Recursive data: a struct cannot hold itself, not even through
# ArcPointer, so a tree lives in an arena, a list of nodes that refer to
# each other by index.
@fieldwise_init
struct Node(Copyable, Movable):
    var label: String
    var children: List[Int]


def depth(arena: List[Node], at: Int) -> Int:
    var d = 0
    for c in arena[at].children:
        d = max(d, depth(arena, c))
    return d + 1


def test_recursive() raises:
    var arena: List[Node] = [Node("leaf", []), Node("mid", [0])]
    arena.append(Node("root", [1, 0]))
    assert_equal(depth(arena, 2), 3)
    arena[1].label = "changed"
    assert_equal(arena[arena[2].children[0]].label, "changed")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
