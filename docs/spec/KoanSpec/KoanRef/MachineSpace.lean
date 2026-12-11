import VersoManual
import KoanRef.MachineSpace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Frame depth and the space promise" =>

:::moduleDocs (fingerprint := "18001785243045741889")
:::

:::readable KoanRef.Machine.Func.TailCallsOnly KoanRef.Machine.Module.TailCallsOnly KoanRef.Machine.Cur.TailOnly (fingerprint := "16676447003171320011")
*Definition: a module whose calls are all tail calls.* A function calls
only by tail calls when no op of its blocks that is not a terminator calls a
function, and a module does when each of its functions does. A state of
the machine runs only tail calls when it runs such a function, from ops of
which none is a call that is not a tail call; when it is about to make a
call that is not a tail call, it does not; when it returns, makes a tail
call or picks one, it does.
:::

:::readable KoanRef.Machine.jump_mem KoanRef.Machine.enter_mem (fingerprint := "15373852022982198770")
*Theorem: a run stays in its function's blocks.* A jump that succeeds goes
to a block of the function, and entering a function starts at the ops of
one of its blocks.
:::

:::readable KoanRef.Machine.Pause.Keeps KoanRef.Machine.pauseWith_keeps (fingerprint := "16549102339356037137")
*Theorem: in a module of tail calls, each step keeps the stack empty.* In
a module whose calls are all tail calls, the machine's steps from a state
that runs only tail calls, with no caller waiting, $`\mathit{ws} = \epsilon`, reach a stop
where each state that a choice goes on to has $`\mathit{ws} = \epsilon`
and runs only tail calls. They never stop at an external call, which only
a call that is not a tail call makes.
:::

:::readable KoanRef.Machine.Reaches KoanRef.Machine.reaches_noCaller KoanRef.Machine.start_tailOnly (fingerprint := "12716219240319139145")
*Theorem: the space promise for a module of tail calls.* A state that the
machine reaches from $`p` is $`p` itself, or a state that a choice where it
stops goes on to. In a module whose calls are all tail calls, every state
reached from a state that runs only tail calls, with no caller waiting, has
no caller waiting, whatever the fuel. A run of a function of the module
starts from such a state: the ops of its entry block. So the machine runs
a chain of tail calls with no caller waiting on its stack
(ADR-2026-11-09-1553).
:::

:::readable KoanRef.Machine.Frame.Ordinary KoanRef.Machine.Cur.Ordinary KoanRef.Machine.Pause.Ordinary (fingerprint := "13069491368839579862")
*Definition: callers of ordinary calls.* A caller that waits is ordinary
when the call it waits for is not a terminator, so not a tail call. A state
about to make a call that pushes a caller, a named or a picked call, is
ordinary when its op is not a terminator; every other state is ordinary. A
stop is ordinary when, at a choice, each state that it goes on to is
ordinary with ordinary callers; at an external call, the caller that makes
it and every caller that waits are ordinary; and at an operation, every
caller that waits is.
:::

:::readable KoanRef.Machine.pauseWith_ordinary KoanRef.Machine.reaches_ordinary KoanRef.Machine.start_ordinary (fingerprint := "7173369549767200600")
*Theorem: no tail call site waits, in every module.* In every module, from
a state that is ordinary with ordinary callers, the machine's steps reach
an ordinary stop, and every state that it reaches is ordinary with
ordinary callers, whatever the fuel. A run starts with no caller waiting,
$`\mathit{ws} = \epsilon`. So each caller that waits made a call that is
not a tail call. The theorem follows the machine without a world: it does
not go on past an external call or an operation that the world answers.
:::

:::readable KoanRef.Machine.pauseWith_call KoanRef.Machine.pauseWith_tail KoanRef.Machine.pauseWith_tailPick (fingerprint := "13583843280645609558")
*Theorem: a call pushes one caller, and a tail call none.* In every module,
a call to a function $`g` of the module, with the callers $`\mathit{ws}`
waiting, runs $`g` in a frame of its own with the callers
$`\mathit{fr}~\mathit{ws}`, where $`\mathit{fr}` is the caller. A tail
call to $`g`, whose result types are its caller's, runs $`g` from the
memories with the caller's frame left and a fresh one entered, with the
callers $`\mathit{ws}` as they were; a picked tail call does the same once
it has picked $`g`. So no tail step adds a caller to the stack of the
machine, under any call (ADR-2026-11-09-1553). A bound on the stack across
a whole run under one call that is not a tail call is
`KoanRef.MachineBound`.
:::
