import VersoManual
import Koan
import KoanSpecSite.ReadableElab
import KoanSpec.ReadableDocs

open Verso.Genre Manual
open KoanSpecSite

set_option pp.rawOnError true

/-!
The chapter on memory of the koan specification, which `KoanSpec.lean`
includes as its fourth chapter. It is a document of its own so that
`KoanSpec.lean` keeps within the file-size budget (ADR-2026-10-28-0724).
Each section renders one module of `lean/Koan`.
-/

#doc (Manual) "Memory" =>

Memory is logical blocks in typed memories (ADR-2026-11-09-1542). This
chapter gives one memory of that model, written once for a unit of any
width, so that every memory of every dialect is an instance of it. It then
makes memory an effect of a run: the memories of a run, the effect that
ops ask for, the layer that adds the memories to a way of computing, the
runs of a function with memory and how they end, their fuel monotonicity,
the obligations that an op's declaration of its effects on memory puts on
its semantics, progress with memory, which asks each op to be total from
any memories, and refinement with memory, which refines memories unit by
unit and asks each op to be monotone from memories that refine others.
Between the model and the effect, it says which addresses an exposed
allocation may be given and which one `koan-ref` gives, how a run's address
policy picks one, how a run's resolver picks the allocation that an integer
turned back into a pointer points into, and how a value of
an integer, a float or a pointer type becomes units of a memory, and units
a value again, at every byte order. The next chapter, on traces, adds the
world outside a run.

{includeReadable "." Koan.Memory.Model "The memory model" KoanSpec.Memory.Model (level := 1)}

{includeReadable "." Koan.Memory.Laws "Memory laws" KoanSpec.Memory.Laws (level := 1)}

{includeReadable "." Koan.Memory.AlignLaws "Aligned access laws" KoanSpec.Memory.AlignLaws (level := 1)}

{includeReadable "." Koan.Memory.Ordering "The ordering of an access" KoanSpec.Memory.Ordering (level := 1)}

{includeReadable "." Koan.Memory.Frames "The memories of a run" KoanSpec.Memory.Frames (level := 1)}

{includeReadable "." Koan.Memory.FrameLaws "Frame laws" KoanSpec.Memory.FrameLaws (level := 1)}

{includeReadable "." Koan.Memory.Refine "Refining memories" KoanSpec.Memory.Refine (level := 1)}

{includeReadable "." Koan.Memory.Address "Addresses" KoanSpec.Memory.Address (level := 1)}

{includeReadable "." Koan.Memory.AddressLaws "Address laws" KoanSpec.Memory.AddressLaws (level := 1)}

{includeReadable "." Koan.Memory.CanonicalLaws "Canonical layout laws" KoanSpec.Memory.CanonicalLaws (level := 1)}

{includeReadable "." Koan.Memory.ExposeLaws "Exposure laws" KoanSpec.Memory.ExposeLaws (level := 1)}

{includeReadable "." Koan.Memory.Policy "Address policies" KoanSpec.Memory.Policy (level := 1)}

{includeReadable "." Koan.Memory.PolicyLaws "Address policy laws" KoanSpec.Memory.PolicyLaws (level := 1)}

{includeReadable "." Koan.Memory.Resolver "Address resolvers" KoanSpec.Memory.Resolver (level := 1)}

{includeReadable "." Koan.Memory.ResolverLaws "Address resolver laws" KoanSpec.Memory.ResolverLaws (level := 1)}

{includeReadable "." Koan.Memory.Encode "Values in units" KoanSpec.Memory.Encode (level := 1)}

{includeReadable "." Koan.Memory.EncodeLaws "Laws of values in units" KoanSpec.Memory.EncodeLaws (level := 1)}

{includeReadable "." Koan.Core.Encode "The core's values in memory" KoanSpec.Core.Encode (level := 1)}

{includeReadable "." Koan.Execution.MemoryEffect "The memory effect" KoanSpec.Execution.MemoryEffect (level := 1)}

{includeReadable "." Koan.Execution.MemoryState "The state layer" KoanSpec.Execution.MemoryState (level := 1)}

{includeReadable "." Koan.Execution.LiftAgree "Computations that keep the memories" KoanSpec.Execution.LiftAgree (level := 1)}

{includeReadable "." Koan.Execution.MemoryRuns "Runs with memory" KoanSpec.Execution.MemoryRuns (level := 1)}

{includeReadable "." Koan.Execution.StatePaths "How a run with memory ends" KoanSpec.Execution.StatePaths (level := 1)}

{includeReadable "." Koan.Execution.MemoryCallAhead "A call with memory, from given memories" KoanSpec.Execution.MemoryCallAhead (level := 1)}

{includeReadable "." Koan.Execution.MemoryMonotone "Runs with memory at every budget" KoanSpec.Execution.MemoryMonotone (level := 1)}

{includeReadable "." Koan.Execution.FunctionAddresses "Addresses of callable symbols" KoanSpec.Execution.FunctionAddresses (level := 1)}

{includeReadable "." Koan.Execution.RunItems "The items a run gives each op" KoanSpec.Execution.RunItems (level := 1)}

{includeReadable "." Koan.Execution.RunStart "The memories a run starts with" KoanSpec.Execution.RunStart (level := 1)}

{includeReadable "." Koan.Execution.MemoryObligations "Memory obligations" KoanSpec.Execution.MemoryObligations (level := 1)}

{includeReadable "." Koan.Execution.MemoryObligationLaws "Meeting the memory obligations" KoanSpec.Execution.MemoryObligationLaws (level := 1)}

{includeReadable "." Koan.Execution.MemoryTotal "Totality with memory" KoanSpec.Execution.MemoryTotal (level := 1)}

{includeReadable "." Koan.Execution.MemoryCallSteps "The steps of a call, with memory" KoanSpec.Execution.MemoryCallSteps (level := 1)}

{includeReadable "." Koan.Execution.MemoryCallPlaces "What a call does at a signature's places, with memory" KoanSpec.Execution.MemoryCallPlaces (level := 1)}

{includeReadable "." Koan.Execution.MemoryProgress "Progress and no stuck path, with memory" KoanSpec.Execution.MemoryProgress (level := 1)}

{includeReadable "." Koan.Execution.MemoryHasPath "Runs with memory have a path" KoanSpec.Execution.MemoryHasPath (level := 1)}

{includeReadable "." Koan.Execution.MemoryLocal "Progress and no stuck path with memory, without calls" KoanSpec.Execution.MemoryLocal (level := 1)}

{includeReadable "." Koan.Execution.MemoryOpRefine "Monotonicity with memory" KoanSpec.Execution.MemoryOpRefine (level := 1)}

{includeReadable "." Koan.Execution.MemoryPoison "Poison obligations with memory" KoanSpec.Execution.MemoryPoison (level := 1)}

{includeReadable "." Koan.Execution.MemoryPathsFrom "Paths of a run with memory" KoanSpec.Execution.MemoryPathsFrom (level := 1)}

{includeReadable "." Koan.Execution.MemoryCallPath "A call with memory, one place at a time" KoanSpec.Execution.MemoryCallPath (level := 1)}

{includeReadable "." Koan.Execution.MemoryStepWays "The ways a step with memory goes on" KoanSpec.Execution.MemoryStepWays (level := 1)}

{includeReadable "." Koan.Execution.MemoryStepPaths "A run of ops with memory, one step at a time" KoanSpec.Execution.MemoryStepPaths (level := 1)}

{includeReadable "." Koan.Execution.MemoryCallsAt "The callee of a call, with memory" KoanSpec.Execution.MemoryCallsAt (level := 1)}

{includeReadable "." Koan.Execution.MemoryFrameRuns "Runs in a call's frame, with memory" KoanSpec.Execution.MemoryFrameRuns (level := 1)}

{includeReadable "." Koan.Execution.MemoryCalls "Runs from given memories" KoanSpec.Execution.MemoryCalls (level := 1)}

{includeReadable "." Koan.Execution.MemoryBlackBox "Calls as black boxes, with memory" KoanSpec.Execution.MemoryBlackBox (level := 1)}

{includeReadable "." Koan.Execution.MemoryCallRefine "A call with memory, refined" KoanSpec.Execution.MemoryCallRefine (level := 1)}

{includeReadable "." Koan.Execution.MemoryTailRefine "A tail call's callee, refined with memory" KoanSpec.Execution.MemoryTailRefine (level := 1)}

{includeReadable "." Koan.Execution.MemoryCalleeAllowed "A callee's return or UB with memory, allowed" KoanSpec.Execution.MemoryCalleeAllowed (level := 1)}

{includeReadable "." Koan.Execution.MemoryRefineUp "Returns and UB with memory, followed back" KoanSpec.Execution.MemoryRefineUp (level := 1)}

{includeReadable "." Koan.Execution.MemoryRefineDown "Running out of fuel with memory, followed back" KoanSpec.Execution.MemoryRefineDown (level := 1)}

{includeReadable "." Koan.Execution.MemoryCalleeBelow "A callee's run out of fuel or return with memory, allowed below" KoanSpec.Execution.MemoryCalleeBelow (level := 1)}

{includeReadable "." Koan.Execution.MemoryRefineBelow "Returns and running out of fuel with memory, allowed below" KoanSpec.Execution.MemoryRefineBelow (level := 1)}

{includeReadable "." Koan.Execution.MemoryRefineRuns "Refined arguments and memories" KoanSpec.Execution.MemoryRefineRuns (level := 1)}

{includeReadable "." Koan.Execution.MemoryReplace "Replacing a callee, with memory" KoanSpec.Execution.MemoryReplace (level := 1)}

{includeReadable "." Koan.Execution.MemoryFinite "Ops of finitely many outcomes" KoanSpec.Execution.MemoryFinite (level := 1)}

{includeReadable "." Koan.Execution.MemoryFiniteRets "Finitely many returns with memory" KoanSpec.Execution.MemoryFiniteRets (level := 1)}

{includeReadable "." Koan.Execution.MemoryFiniteCall "A callee's budget, with ops of finitely many outcomes" KoanSpec.Execution.MemoryFiniteCall (level := 1)}

{includeReadable "." Koan.Execution.MemoryFiniteExit "A terminator's exits, with a budget" KoanSpec.Execution.MemoryFiniteExit (level := 1)}

{includeReadable "." Koan.Execution.MemoryFiniteTail "A tail call's callee that does not run out of fuel" KoanSpec.Execution.MemoryFiniteTail (level := 1)}

{includeReadable "." Koan.Execution.MemoryFiniteDown "Divergence with ops of finitely many outcomes" KoanSpec.Execution.MemoryFiniteDown (level := 1)}

{includeReadable "." Koan.Execution.MemoryFiniteReplace "Congruence in the callee with ops of finitely many outcomes" KoanSpec.Execution.MemoryFiniteReplace (level := 1)}

{includeReadable "." Koan.Execution.MemoryFree "Touching no memory" KoanSpec.Execution.MemoryFree (level := 1)}

{includeReadable "." Koan.Execution.PlaceEffects "The effects at a signature's places" KoanSpec.Execution.PlaceEffects (level := 1)}

{includeReadable "." Koan.Execution.PlaceRuns "Runs at a signature's places" KoanSpec.Execution.PlaceRuns (level := 1)}

{includeReadable "." Koan.Execution.PlaceCalls "A call whose places touch no memory" KoanSpec.Execution.PlaceCalls (level := 1)}

{includeReadable "." Koan.Execution.MemoryFreeRuns "Runs that touch no memory" KoanSpec.Execution.MemoryFreeRuns (level := 1)}

{includeReadable "." Koan.Execution.MemoryFreeReplace "Congruence in a callee that touches no memory" KoanSpec.Execution.MemoryFreeReplace (level := 1)}

{includeReadable "." Koan.Execution.MemoryModes "Modes with memory" KoanSpec.Execution.MemoryModes (level := 1)}

{includeReadable "." Koan.Execution.NaNModes "Exhaustive runs that try a few NaNs" KoanSpec.Execution.NaNModes (level := 1)}

{includeReadable "." Koan.Execution.MemoryAllocLaws "Allocation in the state layer" KoanSpec.Execution.MemoryAllocLaws (level := 1)}

{includeReadable "." Koan.Execution.MemoryLoadLaws "Loads in the state layer" KoanSpec.Execution.MemoryLoadLaws (level := 1)}

{includeReadable "." Koan.Execution.MemoryStoreLaws "Stores in the state layer" KoanSpec.Execution.MemoryStoreLaws (level := 1)}

{includeReadable "." Koan.Execution.MemoryBindLaws "Sequences in the state layer" KoanSpec.Execution.MemoryBindLaws (level := 1)}

{includeReadable "." Koan.Execution.MemoryCopyLaws "Copies of units in the state layer" KoanSpec.Execution.MemoryCopyLaws (level := 1)}

{includeReadable "." Koan.Execution.MemoryExposeLaws "Exposing in the state layer" KoanSpec.Execution.MemoryExposeLaws (level := 1)}

{includeReadable "." Koan.Execution.MemoryFromAddrLaws "Turning integers into pointers in the state layer" KoanSpec.Execution.MemoryFromAddrLaws (level := 1)}

{includeReadable "." Koan.Execution.MemoryPolicyRuns "Runs under every address policy" KoanSpec.Execution.MemoryPolicyRuns (level := 1)}

{includeReadable "." Koan.Execution.MemoryChoiceLaws "Choices in the state layer" KoanSpec.Execution.MemoryChoiceLaws (level := 1)}

{includeReadable "." Koan.Core.Alloca "Stack allocation rules" KoanSpec.Core.Alloca (level := 1)}

{includeReadable "." Koan.Core.Load "Load rules" KoanSpec.Core.Load (level := 1)}

{includeReadable "." Koan.Core.Store "Store rules" KoanSpec.Core.Store (level := 1)}

{includeReadable "." Koan.Core.PtrAccess "Pointer load and store rules" KoanSpec.Core.PtrAccess (level := 1)}

{includeReadable "." Koan.Core.FloatAccess "Float load and store rules" KoanSpec.Core.FloatAccess (level := 1)}

{includeReadable "." Koan.Core.MemCopy "Copy and move rules" KoanSpec.Core.MemCopy (level := 1)}

{includeReadable "." Koan.Core.MemSet "Fill rules" KoanSpec.Core.MemSet (level := 1)}

{includeReadable "." Koan.Core.PtrInt "Rules of pointers as integers" KoanSpec.Core.PtrInt (level := 1)}

{includeReadable "." Koan.Core.FieldAddr "Field address rules" KoanSpec.Core.FieldAddr (level := 1)}

{includeReadable "." Koan.Core.GlobalAddr "Global address rules" KoanSpec.Core.GlobalAddr (level := 1)}

{includeReadable "." Koan.Core.FuncAddr "Function address rules" KoanSpec.Core.FuncAddr (level := 1)}

{includeReadable "." Koan.Core.RuleMaps "The core's rules in another monad" KoanSpec.Core.RuleMaps (level := 1)}

{includeReadable "." Koan.Core.CallMarkers "The markers of a call's aggregates" KoanSpec.Core.CallMarkers (level := 1)}

{includeReadable "." Koan.Core.CallCopies "The copies of a call's aggregates" KoanSpec.Core.CallCopies (level := 1)}

{includeReadable "." Koan.Core.CallCopyMaps "The copies of a call's aggregates under a morphism" KoanSpec.Core.CallCopyMaps (level := 1)}

{includeReadable "." Koan.Core.MemRules "The core's rules with memory" KoanSpec.Core.MemRules (level := 1)}

{includeReadable "." Koan.Core.IndirectCallMemory "Indirect calls with memory" KoanSpec.Core.IndirectCallMemory (level := 1)}

{includeReadable "." Koan.Core.AllocaLaws "Stack allocation obligations" KoanSpec.Core.AllocaLaws (level := 1)}

{includeReadable "." Koan.Core.LoadLaws "Load obligations" KoanSpec.Core.LoadLaws (level := 1)}

{includeReadable "." Koan.Core.LoadReads "A load declared without a read" KoanSpec.Core.LoadReads (level := 1)}

{includeReadable "." Koan.Core.StoreLaws "Store obligations" KoanSpec.Core.StoreLaws (level := 1)}

{includeReadable "." Koan.Core.StoreWrites "A store declared without a write" KoanSpec.Core.StoreWrites (level := 1)}

{includeReadable "." Koan.Core.LoadPtrLaws "Pointer load obligations" KoanSpec.Core.LoadPtrLaws (level := 1)}

{includeReadable "." Koan.Core.StorePtrLaws "Pointer store obligations" KoanSpec.Core.StorePtrLaws (level := 1)}

{includeReadable "." Koan.Core.LoadFloatLaws "Float load obligations" KoanSpec.Core.LoadFloatLaws (level := 1)}

{includeReadable "." Koan.Core.StoreFloatLaws "Float store obligations" KoanSpec.Core.StoreFloatLaws (level := 1)}

{includeReadable "." Koan.Core.MemCopyLaws "Copy and move obligations" KoanSpec.Core.MemCopyLaws (level := 1)}

{includeReadable "." Koan.Core.MemCopyPoison "Copy and move poison obligations" KoanSpec.Core.MemCopyPoison (level := 1)}

{includeReadable "." Koan.Core.MemSetLaws "Fill obligations" KoanSpec.Core.MemSetLaws (level := 1)}

{includeReadable "." Koan.Core.MemSetPoison "Fill poison obligations" KoanSpec.Core.MemSetPoison (level := 1)}

{includeReadable "." Koan.Core.PtrIntLaws "Pointers as integers obligations" KoanSpec.Core.PtrIntLaws (level := 1)}

{includeReadable "." Koan.Core.FieldAddrLaws "Field address obligations" KoanSpec.Core.FieldAddrLaws (level := 1)}

{includeReadable "." Koan.Core.GlobalAddrLaws "Global address obligations" KoanSpec.Core.GlobalAddrLaws (level := 1)}

{includeReadable "." Koan.Core.FuncAddrLaws "Function address obligations" KoanSpec.Core.FuncAddrLaws (level := 1)}

{includeReadable "." Koan.Core.TreeRules "The core dialect in the tree of choices" KoanSpec.Core.TreeRules (level := 1)}

{includeReadable "." Koan.Core.Modes "The core dialect's modes" KoanSpec.Core.Modes (level := 1)}

{includeReadable "." Koan.Core.CallCopyLaws "The laws of the copies of a call's aggregates" KoanSpec.Core.CallCopyLaws (level := 1)}

{includeReadable "." Koan.Core.CallCopyPlaces "The declared effects of the copies of a call's aggregates" KoanSpec.Core.CallCopyPlaces (level := 1)}

{includeReadable "." Koan.Core.CallUnmarked "Functions with no copy marker" KoanSpec.Core.CallUnmarked (level := 1)}

{includeReadable "." Koan.Core.MemoryRuns "Core functions with memory" KoanSpec.Core.MemoryRuns (level := 1)}

{includeReadable "." Koan.Core.MemoryCallRefine "Congruence in a core callee" KoanSpec.Core.MemoryCallRefine (level := 1)}
