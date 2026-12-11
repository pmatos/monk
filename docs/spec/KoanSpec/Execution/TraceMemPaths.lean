import VersoManual
import Koan.Execution.TraceMemPaths
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Memory paths before the first world interaction" =>

:::moduleDocs (fingerprint := "6665048455840280857")
:::

:::readable Koan.MemoryTrace.MemoryMonad Koan.MemoryTrace.TracedMonad Koan.MemoryTrace.FollowsMem Koan.MemoryTrace.FollowsMem.liftMem (fingerprint := "580881580157278477")
*Path correspondence.* From the same memories, a traced computation
reproduces each value and final memory with an empty trace and the same
escaped list. It also reproduces each UB reason except the external-call and volatile-access
stand-ins. Lifting a memory computation establishes this correspondence.
:::

:::readable Koan.MemoryTrace.FollowsMem.pureVal Koan.MemoryTrace.FollowsMem.bind Koan.MemoryTrace.FollowsMem.ExceptPath Koan.MemoryTrace.FollowsMem.pureExcept Koan.MemoryTrace.FollowsMem.check Koan.MemoryTrace.FollowsMem.liftExceptT Koan.MemoryTrace.FollowsMem.bindExcept Koan.MemoryTrace.FollowsMem.frame Koan.MemoryTrace.FollowsMem.tail Koan.MemoryTrace.FollowsMem.callWith Koan.MemoryTrace.FollowsMem.tailBody (fingerprint := "14537994731018629752")
*Interpreter steps.* Returning a value, checking an input, lifting an
operation, sequencing computations and entering and leaving a call frame
all preserve the matching path. In a sequence the second computation
starts in the memory the first leaves. An ordinary UB propagates with its
original reason.
A tail call's frame keeps the memory paths followed too, and so does a
{ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] whose callee's
bodies keep them.
So does a tail call's hop.
:::

:::readable Koan.MemoryTrace.FollowsMem.external Koan.MemoryTrace.FollowsMem.standIn Koan.OpFollowsMem Koan.OpLiftsMem.follows Koan.Func.runOps_followsMem Koan.Func.run_followsMem Koan.HooksFollowMem Koan.HooksFollowMem.of_default Koan.MemoryTrace.FollowsMem.bindRelation (fingerprint := "11154554435020353290")
*Induction on fuel.* An operation with a world-free stand-in places no silent-path requirement on its actual interaction. A memory call to a declaration ends only in the
stand-in UB. Every path covered by the correspondence therefore goes
through ordinary ops or calls to defined functions. Induction follows its
choices through blocks and recursive calls, using the same budget in
both interpreters.

A call follows the places of its signature in the same way: what it does at
each place has, for each world-free result other than a stand-in, a
matching silent path in the traced interpreter. Matching silent paths are
kept by binds, and the places that do the default in both interpreters have
them.
:::

:::readable Koan.Func.traceObservable_of_internalMemEnd (pin := Koan.OpFollowsMem) (pin := Koan.IsWorldStandIn) (fingerprint := "13537343201420074068")
*Theorem.* Suppose each ordinary op has the same rule with memory and in
the traced interpreter. Take a memory path that returns, or hits UB for a
reason other than either world-free stand-in. The traced interpreter makes
the same choices along this path, including calls to local functions and
the entry and exit of their frames. It shows an empty trace and reaches
the same end. Other paths may call declarations and interact with a world.
:::
