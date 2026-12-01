"""Stack needs from the calls and stack allocations that lowering emitted,
not reconstructed koan.

A need includes the function's frame, return address and saved `%rbp`,
the most that its `alloca`s move `%rsp` down when each runs at most once
per call, plus its deepest call or runtime helper. Calls inside one cycle
do not count; the cycle and every function reaching it are marked
unbounded, as is a function with an `alloca` that may run more than once
per call, and every function reaching it. All arithmetic saturates.
Tarjan's traversal keeps its path on the heap, so a chain of calls, or
of blocks, takes no native stack per function or block.

See `docs/decisions/x86-64-backend-executable.md#the-figure`.
"""


@fieldwise_init
struct Need(Copyable, Equatable, ImplicitlyCopyable, Movable, Writable):
    """The stack a run of one function needs."""

    var bytes: UInt64
    """The bytes below the caller's return address: the most that any run
    uses when the function is bounded, and otherwise the most that a run
    uses when it makes no call within a cycle and runs no `alloca` more
    than once."""
    var unbounded: Bool
    """Whether a run may need more than `bytes`, as many more as its
    arguments say: a cycle of calls is reachable from the function, or
    an `alloca` that may run more than once per call is."""

    def __init__(out self):
        """No bytes, and bounded."""
        self.bytes = 0
        self.unbounded = False

    def write_to(self, mut writer: Some[Writer]):
        """Writes the need, as a test's message shows it."""
        writer.write("Need(", self.bytes, ", ", self.unbounded, ")")


struct Function(Copyable, Movable):
    """Emitted stack facts for one function. Call indices address this same
    module's function order; outgoing bytes exclude the return address."""

    var frame: Int32
    """The frame's size."""
    var calls: List[Tuple[Int, UInt64]]
    """One emitted call each: its callee's index and peak outgoing argument
    bytes."""
    var helper_stack: UInt64
    """The stack that a call of a runtime helper uses."""
    var allocas: UInt64
    """The most that the function's `alloca`s that run at most once per
    call move `%rsp` down, together."""
    var unbounded: Bool
    """Whether one of its `alloca`s may run more than once per call."""

    def __init__(out self):
        """The facts of a function with no frame and nothing emitted."""
        self.frame = 0
        self.calls = List[Tuple[Int, UInt64]]()
        self.helper_stack = 0
        self.allocas = 0
        self.unbounded = False


def saturating_add(a: UInt64, b: UInt64) -> UInt64:
    """`a + b`, or the largest `UInt64` when that overflows."""
    if a > UInt64.max - b:
        return UInt64.max
    return a + b


def unsigned_abs(v: Int32) -> UInt64:
    """The magnitude of `v`, which `Int32.min` has too."""
    if v < 0:
        return UInt64(-Int(v))
    return UInt64(v)


def needs(functions: List[Function]) -> List[Need]:
    """Complete stack needs, in function order. Only lowering constructs the
    facts; this calculation knows nothing about koan types or call
    placement."""
    var n = len(functions)
    var out = List[Need](length=n, fill=Need())
    var component = List[Int](length=n, fill=0)
    var edges = List[List[Int]](capacity=n)
    for f in functions:
        var e = List[Int](capacity=len(f.calls))
        for c in f.calls:
            e.append(c[0])
        edges.append(e^)
    # Each component comes after every component that it calls, whose
    # needs are known by then; a call within the component does not count.
    var all = components(edges)
    for c in range(len(all)):
        ref members = all[c]
        for f in members:
            component[f] = c + 1
        var cycle = cyclic(members, edges)
        for f in members:
            var need = Need(
                functions[f].helper_stack, cycle or functions[f].unbounded
            )
            for call in functions[f].calls:
                var g = call[0]
                if component[g] == c + 1:
                    continue
                var below = out[g]
                need.bytes = max(
                    need.bytes, saturating_add(call[1], below.bytes)
                )
                need.unbounded = need.unbounded or below.unbounded
            var own = saturating_add(
                saturating_add(unsigned_abs(functions[f].frame), 16),
                functions[f].allocas,
            )
            need.bytes = saturating_add(need.bytes, own)
            out[f] = need
    return out^


def cyclic(members: List[Int], edges: List[List[Int]]) -> Bool:
    """Whether the component `members` of the graph `edges` is a cycle:
    more than one node, or one with an edge to itself."""
    return len(members) > 1 or members[0] in edges[members[0]]


def components(edges: List[List[Int]]) -> List[List[Int]]:
    """The strongly connected components of a graph whose node `n` has an
    edge to each node of `edges[n]`, by Tarjan's algorithm, each after
    every component that it reaches. A component is one node, or the nodes
    of a cycle."""
    comptime UNSEEN = Int.max
    var n = len(edges)
    var order = List[Int](length=n, fill=UNSEEN)
    var low = List[Int](length=n, fill=0)
    var on_path = List[Bool](length=n, fill=False)
    var path = List[Int]()
    var out = List[List[Int]]()
    var next = 0
    for root in range(n):
        if order[root] != UNSEEN:
            continue
        # The nodes being visited, each with its next edge to follow.
        var work: List[Tuple[Int, Int]] = [(root, 0)]
        order[root] = next
        low[root] = next
        next += 1
        path.append(root)
        on_path[root] = True
        while len(work) > 0:
            var top = work[len(work) - 1]
            var f = top[0]
            var k = top[1]
            if k < len(edges[f]):
                var g = edges[f][k]
                work[len(work) - 1] = (f, k + 1)
                if order[g] == UNSEEN:
                    order[g] = next
                    low[g] = next
                    next += 1
                    path.append(g)
                    on_path[g] = True
                    work.append((g, 0))
                elif on_path[g]:
                    low[f] = min(low[f], order[g])
                continue
            _ = work.pop()
            if len(work) > 0:
                var caller = work[len(work) - 1][0]
                low[caller] = min(low[caller], low[f])
            if low[f] == order[f]:
                var members = List[Int]()
                while len(path) > 0:
                    var g = path.pop()
                    on_path[g] = False
                    members.append(g)
                    if g == f:
                        break
                out.append(members^)
    return out^
