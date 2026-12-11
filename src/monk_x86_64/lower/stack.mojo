"""Stack needs from the calls and stack allocations that lowering emitted,
not reconstructed koan.

A need includes the function's frame, return address and saved `%rbp`,
the most that its `alloca`s move `%rsp` down when each runs at most once
per call, plus its deepest call or runtime helper. Calls inside one cycle
do not count; the cycle and every function reaching it are marked
unbounded, as is a function with an `alloca` that may run more than once
per call, a function that calls C, and every function reaching either.
The need of a function that calls C counts its outgoing arguments and
return address, and the known frames of the callbacks C may make. All
arithmetic saturates.
Tarjan's traversal keeps its path on the heap, so a chain of calls, or
of blocks, takes no native stack per function or block.

See `docs/decisions/x86-64-backend-executable.md#the-figure`.
"""

from monk_x86_64.lower.callee import Callee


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
    arguments say: a cycle of calls is reachable from the function, an
    `alloca` that may run more than once per call is, or a call to C,
    whose own frames and repeated callbacks have no known depth."""

    def __init__(out self):
        """No bytes, and bounded."""
        self.bytes = 0
        self.unbounded = False

    def write_to(self, mut writer: Some[Writer]):
        """Writes the need, as a test's message shows it."""
        writer.write("Need(", self.bytes, ", ", self.unbounded, ")")


struct Function(Copyable, Movable):
    """Emitted stack facts for one function. Call indices address this same
    module's function order; outgoing bytes exclude the return address.
    Lowerings record ordinary, observer and tail calls through the methods
    here, which own call classification and the foreign/callback peaks."""

    var frame: Int32
    """The frame's size."""
    var calls: List[Tuple[Int, UInt64]]
    """One emitted call each: its callee's index and peak outgoing argument
    bytes."""
    var tails: List[Int]
    """One emitted proper tail call each: its callee's index, whose frame
    replaces this one's rather than summing with it."""
    var helper_stack: UInt64
    """The stack that a call of a runtime helper uses."""
    var foreign_stack: UInt64
    """The peak outgoing argument bytes and return address of a call to C."""
    var callback_stack: UInt64
    """The peak argument space and C return address at a site permitting callbacks."""
    var callback_target: Bool
    """Whether C can obtain this function's address or use its public name."""
    var allocas: UInt64
    """The most that the function's `alloca`s that run at most once per
    call move `%rsp` down, together."""
    var unbounded: Bool
    """Whether one of its `alloca`s may run more than once per call."""

    def __init__(out self):
        """The facts of a function with no frame and nothing emitted."""
        self.frame = 0
        self.calls = List[Tuple[Int, UInt64]]()
        self.tails = List[Int]()
        self.helper_stack = 0
        self.foreign_stack = 0
        self.callback_stack = 0
        self.callback_target = False
        self.allocas = 0
        self.unbounded = False

    def record_call(mut self, target: Callee, outgoing: UInt64):
        """Record an ordinary call's resolved target and emitted outgoing
        argument bytes, excluding its return address. A declaration's
        `nocallback` promise suppresses only its callback allowance."""
        if target.index:
            self.calls.append((target.index.value(), outgoing))
        else:
            self._record_foreign(outgoing, not target.nocallback)

    def record_observer(mut self, outgoing: UInt64 = 0):
        """Record a C observer that cannot call back into koan. `outgoing`
        is temporary caller space live during the call, without its return
        address."""
        self._record_foreign(outgoing, False)

    def record_tail(mut self, index: Int):
        """Record a validated local tail target whose frame replaces ours."""
        self.tails.append(index)

    def _record_foreign(mut self, outgoing: UInt64, callbacks: Bool):
        var peak = saturating_add(outgoing, 8)
        self.foreign_stack = max(self.foreign_stack, peak)
        if callbacks:
            self.callback_stack = max(self.callback_stack, peak)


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
    var edges = List[List[Int]](capacity=n)
    var callback_site = False
    var callback_target = False
    for f in functions:
        callback_site = callback_site or f.callback_stack > 0
        callback_target = callback_target or f.callback_target
        var e = List[Int](capacity=len(f.calls) + len(f.tails))
        for c in f.calls:
            e.append(c[0])
        for t in f.tails:
            e.append(t)
        edges.append(e^)
    # Each component comes after every component that it calls, whose
    # needs are known by then; a call within the component does not count.
    var all = components(edges)
    var unused = List[Bool]()
    if not callback_site or not callback_target:
        return count_needs(functions, edges, all, 0, unused)
    var reenters = List[Bool](length=n, fill=False)
    var direct = count_needs(functions, edges, all, 0, reenters)
    var nested: UInt64 = 0
    var terminal: UInt64 = 0
    for i in range(n):
        if functions[i].callback_target:
            if reenters[i]:
                nested = saturating_add(nested, direct[i].bytes)
            else:
                terminal = max(terminal, direct[i].bytes)
    return count_needs(
        functions, edges, all, saturating_add(nested, terminal), unused
    )


def count_needs(
    functions: List[Function],
    edges: List[List[Int]],
    all: List[List[Int]],
    callback: UInt64,
    mut reenters: List[Bool],
) -> List[Need]:
    """Count local frames to the next opaque call. In the second pass the
    known local paths from callback entries are also counted. Before
    repeating a callback, a nested chain can enter each re-entering target
    at most once and end at one terminal target. Repeated callbacks and
    the opaque frames themselves remain of unknown depth."""
    var n = len(functions)
    var out = List[Need](length=n, fill=Need())
    var component = List[Int](length=n, fill=0)
    for c in range(len(all)):
        ref members = all[c]
        for f in members:
            component[f] = c + 1
        var cycle = cyclic(members, edges)
        # A cycle grows the stack only when one of its edges pushes a
        # waiting frame; a cycle of tail calls keeps one frame.
        var grows = cycle and pushes(members, functions, component, c + 1)
        # All members can reach the same opaque calls, including a site
        # on another member of a local recursion cycle.
        var calls_world = False
        if len(reenters) > 0:
            for f in members:
                calls_world = calls_world or functions[f].callback_stack > 0
                for g in edges[f]:
                    if component[g] != c + 1 and reenters[g]:
                        calls_world = True
            for f in members:
                reenters[f] = calls_world
        for f in members:
            ref facts = functions[f]
            var foreign = facts.foreign_stack
            if facts.callback_stack > 0:
                foreign = max(
                    foreign, saturating_add(facts.callback_stack, callback)
                )
            var above = max(facts.helper_stack, foreign)
            var unbounded = grows or facts.unbounded or foreign > 0
            for call in functions[f].calls:
                var g = call[0]
                if component[g] == c + 1:
                    continue
                var below = out[g]
                above = max(above, saturating_add(call[1], below.bytes))
                unbounded = unbounded or below.unbounded
            var own = saturating_add(
                saturating_add(unsigned_abs(functions[f].frame), 16),
                functions[f].allocas,
            )
            var need = Need(saturating_add(above, own), unbounded)
            # A tail call drops this frame before its callee's runs, so the
            # two are never live together: the callee's need replaces it.
            for g in functions[f].tails:
                if component[g] == c + 1:
                    continue
                var below = out[g]
                need.bytes = max(need.bytes, below.bytes)
                need.unbounded = need.unbounded or below.unbounded
            out[f] = need
        # Within the component, a tail edge replaces the frame too, so each
        # member needs the most along the component's tail edges.
        tail_closure(members, functions, component, c + 1, out)
    return out^


def pushes(
    members: List[Int],
    functions: List[Function],
    component: List[Int],
    mark: Int,
) -> Bool:
    """Whether the component holds an ordinary call between two of its
    members. Such a call lies on a cycle and grows the stack; a cycle of
    proper tail calls replaces one frame instead."""
    for f in members:
        for call in functions[f].calls:
            if component[call[0]] == mark:
                return True
    return False


def tail_closure(
    members: List[Int],
    functions: List[Function],
    component: List[Int],
    mark: Int,
    mut out: List[Need],
) -> None:
    """Folds a component's internal tail edges into `out`: a member that
    tail-calls another of the component needs the most of their frames. A
    pass per member follows every path of the component."""
    for _ in range(len(members)):
        for f in members:
            for g in functions[f].tails:
                if component[g] != mark:
                    continue
                out[f].bytes = max(out[f].bytes, out[g].bytes)
                out[f].unbounded = out[f].unbounded or out[g].unbounded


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
