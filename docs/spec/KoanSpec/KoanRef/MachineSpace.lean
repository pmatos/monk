import VersoManual
import KoanRef.MachineSpace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Frame depth and the space promise" =>

:::moduleDocs (fingerprint := "4038220933725465874")
:::

:::readable KoanRef.Machine.Func.TailCallsOnly KoanRef.Machine.Module.TailCallsOnly KoanRef.Machine.Wait.Top KoanRef.Machine.Cur.TailOnly (fingerprint := "16031293856657087797")
*Definition: a module whose calls are all tail calls.* A function calls
only by tail calls when no op of its blocks that is not a terminator calls a
function, and a module does when each of its functions does. What waits on
the machine's stack, $`\mathit{ws}`, is at the top of a run when it is at
most one function, which no koan op called: the run's first function,
which waits for its own results. A state of the machine runs only tail
calls when it runs such a function, or gives one its arguments, from ops
of which none is a call that is not a tail call, with at most the top of
the run waiting; when it is about to make a call that is not a tail call,
it does not; when it returns, makes a tail call or picks one, it does, with
at most the top of the run waiting; when it gives the results of a function
that waits, it does when no koan op called that function, with at most the
top of the run waiting below it. Only the start of the run's first function
makes its results' slots, with nothing waiting yet.
:::

:::readable KoanRef.Machine.Wait.Top.tail KoanRef.Machine.Cur.TailOnly.top (fingerprint := "12130280892057976157")
*Theorem: the top of a run.* When the stack $`w~\mathit{ws}` is at the top
of a run, $`w` has no caller and $`\mathit{ws}` is at the top of a run too.
A state that runs only tail calls has at most the top of the run waiting.
:::

:::readable KoanRef.Machine.jump_mem KoanRef.Machine.enter_mem (fingerprint := "15373852022982198770")
*Theorem: a run stays in its function's blocks.* A jump that succeeds goes
to a block of the function, and entering a function starts at the ops of
one of its blocks.
:::

:::readable KoanRef.Machine.Pause.Keeps KoanRef.Machine.pauseWith_keeps (fingerprint := "4395964744779004902")
*Theorem: in a module of tail calls, each step keeps the stack at the top.*
In a module whose calls are all tail calls, the machine's steps from a
state that runs only tail calls reach a stop where each state that a choice
goes on to runs only tail calls, so has at most the run's first function
waiting and no caller. They never stop at an external call, which only a
call that is not a tail call makes.
:::

:::readable KoanRef.Machine.Reaches KoanRef.Machine.reaches_noCaller KoanRef.Machine.start_tailOnly (fingerprint := "9058615147936493721")
*Theorem: the space promise for a module of tail calls.* A state that the
machine reaches from $`p` is $`p` itself, or a state that a choice where it
stops goes on to. In a module whose calls are all tail calls, every state
reached from a state that runs only tail calls has at most the run's first
function waiting, and no caller, whatever the fuel. A run of a function of
the module starts from such a state: the slots of its results, with nothing
waiting. So the machine runs a chain of tail calls with no caller waiting
on its stack (ADR-2026-11-09-1553).
:::

:::readable KoanRef.Machine.Frame.Ordinary KoanRef.Machine.Wait.Ordinary KoanRef.Machine.Cur.Ordinary KoanRef.Machine.Pause.Ordinary (fingerprint := "8126646485727506652")
*Definition: callers of ordinary calls.* A caller is ordinary when the call
it makes is not a terminator, so not a tail call, and a function that waits
is ordinary when its caller, if it has one, is. A state about to make a
call that pushes what waits for it, a named or a picked call, is ordinary
when its op is not a terminator; a state that makes a call's slots is
ordinary when its caller, if any, is; a state that gives a call's results
is ordinary when what waited for them is; every other state is ordinary. A
stop is ordinary when, at a choice, each state that it goes on to is
ordinary with ordinary functions waiting; at an external call, the caller
that makes it and every function that waits are ordinary; and at an
operation, every function that waits is.
:::

:::readable KoanRef.Machine.pauseWith_ordinary KoanRef.Machine.reaches_ordinary KoanRef.Machine.start_ordinary (fingerprint := "746924257534056791")
*Theorem: no tail call site waits, in every module.* In every module, from
a state that is ordinary with ordinary functions waiting, the machine's
steps reach an ordinary stop, and every state that it reaches is ordinary
with ordinary functions waiting, whatever the fuel. A run starts with
nothing waiting, $`\mathit{ws} = \epsilon`, from the slots of its first
function's results, which no caller made. So each caller that waits made a
call that is not a tail call. The theorem follows the machine without a
world: it does not go on past an external call or an operation that the
world answers.
:::

:::readable KoanRef.Machine.pauseWith_call KoanRef.Machine.pauseWith_slot KoanRef.Machine.pauseWith_arg KoanRef.Machine.pauseWith_tail KoanRef.Machine.pauseWith_tailPick (fingerprint := "13766413683807165907")
*Theorem: a call pushes one function that waits, and a tail call none.* In
every module, a call to a function $`g` of the module, with $`\mathit{ws}`
waiting, makes the slots of the results of $`g`, with its caller
$`\mathit{fr}` to resume. With the slots made, it pushes one function that
waits, $`w~\mathit{ws}`, where $`w` holds $`\mathit{fr}`, the result
attributes of $`g` and the slots, and gives $`g` its arguments in a frame of
its own; with the arguments given, the ops of the entry block of $`g` run
with them bound to its parameters. A tail call to $`g`, whose result types
are its caller's, gives $`g` its arguments from the memories with the
caller's frame left and a fresh one entered, with $`\mathit{ws}` as it was;
a picked tail call does the same once it has picked $`g`. So no tail step
adds to the stack of the machine, under any call (ADR-2026-11-09-1553). A
bound on the stack across a whole run under one call that is not a tail
call is `KoanRef.MachineBound`.
:::
