import VersoManual
import Koan
import KoanSpecSite.ReadableElab
import KoanSpec.ReadableDocs

open Verso.Genre Manual
open KoanSpecSite

set_option pp.rawOnError true

/-!
The chapter on one scripted world for callbacks and assembly, which
`KoanSpec.lean` includes after the chapter on traces. It is a document of
its own so that the chapter on traces keeps within the file-size budget
(ADR-2026-10-28-0724). Each section renders one module of `lean/Koan`, but
for the last two, which render the machine and its words from `lean/KoanRef`.
-/

#doc (Manual) "Callbacks and assembly in one world" =>

A core and GPU run can call back into its module from inside an external
call, and it can run inline assembly and volatile accesses, inside a
callback and outside one. One ordered script answers every visible act of
such a run, and one keyed table answers every block without `observable`,
at every callback depth. This chapter gives the scripted rules of such a
run, proves that each of its paths is admitted by the observed callback
runs with assembly, and gives the machine that `koan-ref` runs for it.

{includeReadable "." Koan.Execution.ScriptTreeMono "Widening how a script answers an act" KoanSpec.Execution.ScriptTreeMono (level := 1)}

{includeReadable "." Koan.Gpu.AsmCallbackRun "One scripted world for calls, callbacks, volatile accesses and assembly" KoanSpec.Gpu.AsmCallbackRun (level := 1)}

{includeReadable "." Koan.Gpu.AsmCallbackRules "Admitting scripted runs with callbacks and assembly" KoanSpec.Gpu.AsmCallbackRules (level := 1)}

{includeReadable "." KoanRef.AsmCallbackWords "The words of a world with callbacks and assembly" KoanSpec.KoanRef.AsmCallbackWords (level := 1)}

{includeReadable "." KoanRef.AsmCallbackRun "The callback machine with assembly" KoanSpec.KoanRef.AsmCallbackRun (level := 1)}
