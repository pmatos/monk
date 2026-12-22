import VersoManual
import Koan
import KoanSpecSite.ReadableElab
import KoanSpec.ReadableDocs

open Verso.Genre Manual
open KoanSpecSite

set_option pp.rawOnError true

/-!
The chapter on execution of the koan specification, which `KoanSpec.lean`
includes as its third chapter. It is a document of its own so that
`KoanSpec.lean` keeps within the file-size budget (ADR-2026-10-28-0724).
Each section renders one module of `lean/Koan`, but for the sections on the
space promise, which render `KoanRef.MachineSpace`, `KoanRef.MachineChain`,
`KoanRef.MachinePause`, `KoanRef.MachineBound`, `KoanRef.ScriptSpace` and
`KoanRef.CallbackSpace` from `lean/KoanRef`.
-/

#doc (Manual) "Execution" =>

{includeReadable "." Koan.Execution.Values "Values and refinement" KoanSpec.Execution.Values (level := 1)}

{includeLiterate "." Koan.Execution.PoisonUB "Poison and immediate UB" (level := 1)}

{includeReadable "." Koan.Execution.Effects "Effects and op semantics" KoanSpec.Execution.Effects (level := 1)}

{includeReadable "." Koan.Execution.Behaviour "Outcomes and behaviours" KoanSpec.Execution.Behaviour (level := 1)}

{includeReadable "." Koan.Execution.Frame "The frame effect" KoanSpec.Execution.Frame (level := 1)}

{includeReadable "." Koan.Execution.Fuel "Fuel and progress" KoanSpec.Execution.Fuel (level := 1)}

{includeReadable "." Koan.Execution.Refinement "Refinement" KoanSpec.Execution.Refinement (level := 1)}

{includeReadable "." Koan.Execution.OpEffects "Effect sets" KoanSpec.Execution.OpEffects (level := 1)}

{includeReadable "." Koan.Execution.Propagation "Poison classes" KoanSpec.Execution.Propagation (level := 1)}

{includeReadable "." Koan.Execution.EffectLaws "Effect obligations" KoanSpec.Execution.EffectLaws (level := 1)}

{includeReadable "." Koan.Execution.AddressObligations "Addresses and the declared allocation" KoanSpec.Execution.AddressObligations (level := 1)}

{includeReadable "." Koan.Core.Values "Core values" KoanSpec.Core.Values (level := 1)}

{includeReadable "." Koan.Core.OpEffects "Core effects" KoanSpec.Core.OpEffects (level := 1)}

{includeReadable "." Koan.Core.Poison "Core poison classes" KoanSpec.Core.Poison (level := 1)}

{includeReadable "." Koan.Core.Unlawful "Semantics the obligations reject" KoanSpec.Core.Unlawful (level := 1)}

{includeReadable "." Koan.Execution.ExtCall "The external-call rule" KoanSpec.Execution.ExtCall (level := 1)}

{includeReadable "." Koan.Execution.RunParts "The parts of a run" KoanSpec.Execution.RunParts (level := 1)}

{includeReadable "." Koan.Execution.CallPlaces "Where a call starts its callee" KoanSpec.Execution.CallPlaces (level := 1)}

{includeReadable "." Koan.Execution.CallDefaultsAt "The defaults at the places of one function" KoanSpec.Execution.CallDefaultsAt (level := 1)}

{includeReadable "." Koan.Execution.CallPlacesSet "Where a call starts its callee, in the set monad" KoanSpec.Execution.CallPlacesSet (level := 1)}

{includeReadable "." Koan.Execution.ExternalCallPlaces "The frame of a marked external call" KoanSpec.Execution.ExternalCallPlaces (level := 1)}


{includeReadable "." Koan.Execution.CallRelation "Relating two calls place by place" KoanSpec.Execution.CallRelation (level := 1)}

{includeReadable "." Koan.Execution.CallRelation "Relating two calls place by place" KoanSpec.Execution.CallRelation (level := 1)}

{includeReadable "." Koan.Execution.Interpreter "The interpreter" KoanSpec.Execution.Interpreter (level := 1)}

{includeReadable "." Koan.Core.Arith "Arithmetic rules" KoanSpec.Core.Arith (level := 1)}

{includeReadable "." Koan.Core.Wrap "Wrap flag rules" KoanSpec.Core.Wrap (level := 1)}

{includeReadable "." Koan.Core.Freeze "The freeze rule" KoanSpec.Core.Freeze (level := 1)}

{includeReadable "." Koan.Core.Bitwise "Bitwise and shift rules" KoanSpec.Core.Bitwise (level := 1)}

{includeReadable "." Koan.Core.Width "Width change rules" KoanSpec.Core.Width (level := 1)}

{includeReadable "." Koan.Core.Div "Division rules" KoanSpec.Core.Div (level := 1)}

{includeReadable "." Koan.Core.Compare "Comparison and selection rules" KoanSpec.Core.Compare (level := 1)}

{includeReadable "." Koan.Core.FloatFlags "Fast-math flag rules" KoanSpec.Core.FloatFlags (level := 1)}

{includeReadable "." Koan.Core.FloatCompare "Float comparison rules" KoanSpec.Core.FloatCompare (level := 1)}

{includeReadable "." Koan.Core.FloatArith "Float arithmetic rules" KoanSpec.Core.FloatArith (level := 1)}

{includeReadable "." Koan.Core.FloatRem "Float remainder rules" KoanSpec.Core.FloatRem (level := 1)}

{includeReadable "." Koan.Core.FloatBitcast "Bit cast rules" KoanSpec.Core.FloatBitcast (level := 1)}

{includeReadable "." Koan.Core.FloatOfInt "Conversion rules" KoanSpec.Core.FloatOfInt (level := 1)}

{includeReadable "." Koan.Core.FloatConvert "Format conversion rules" KoanSpec.Core.FloatConvert (level := 1)}

{includeReadable "." Koan.Core.Pointer "Pointer offset rules" KoanSpec.Core.Pointer (level := 1)}

{includeReadable "." Koan.Core.FloatToInt "Integer conversion rules" KoanSpec.Core.FloatToInt (level := 1)}

{includeReadable "." Koan.Core.Control "Control-flow rules" KoanSpec.Core.Control (level := 1)}

{includeReadable "." Koan.Core.Branch "Branch rules" KoanSpec.Core.Branch (level := 1)}

{includeReadable "." Koan.Core.Call "Call rules" KoanSpec.Core.Call (level := 1)}

{includeReadable "." Koan.Core.IndirectCallLaws "Indirect calls across execution models" KoanSpec.Core.IndirectCallLaws (level := 1)}

{includeReadable "." Koan.Core.IndirectCall "Resolving a function pointer" KoanSpec.Core.IndirectCall (level := 1)}

{includeReadable "." Koan.Core.Semantics "Core op semantics" KoanSpec.Core.Semantics (level := 1)}

{includeReadable "." Koan.Core.ArithLaws "Constant obligations" KoanSpec.Core.ArithLaws (level := 1)}

{includeReadable "." Koan.Core.WrapLaws "Arithmetic obligations" KoanSpec.Core.WrapLaws (level := 1)}

{includeReadable "." Koan.Core.FreezeLaws "Freeze obligations" KoanSpec.Core.FreezeLaws (level := 1)}

{includeReadable "." Koan.Core.BitwiseLaws "Bitwise and shift obligations" KoanSpec.Core.BitwiseLaws (level := 1)}

{includeReadable "." Koan.Core.WidthLaws "Width change obligations" KoanSpec.Core.WidthLaws (level := 1)}

{includeReadable "." Koan.Core.DivLaws "Division obligations" KoanSpec.Core.DivLaws (level := 1)}

{includeReadable "." Koan.Core.CompareLaws "Comparison and selection obligations" KoanSpec.Core.CompareLaws (level := 1)}

{includeReadable "." Koan.Core.FloatCompareLaws "Float comparison obligations" KoanSpec.Core.FloatCompareLaws (level := 1)}

{includeReadable "." Koan.Core.FloatResultLaws "Float result obligations" KoanSpec.Core.FloatResultLaws (level := 1)}

{includeReadable "." Koan.Core.FloatArithLaws "Float arithmetic obligations" KoanSpec.Core.FloatArithLaws (level := 1)}

{includeReadable "." Koan.Core.FloatFlagLaws "Dropping fast-math flags" KoanSpec.Core.FloatFlagLaws (level := 1)}

{includeReadable "." Koan.Core.FloatBitcastLaws "Bit cast obligations" KoanSpec.Core.FloatBitcastLaws (level := 1)}

{includeReadable "." Koan.Core.FloatOfIntLaws "Conversion obligations" KoanSpec.Core.FloatOfIntLaws (level := 1)}

{includeReadable "." Koan.Core.FloatConvertLaws "Format conversion obligations" KoanSpec.Core.FloatConvertLaws (level := 1)}

{includeReadable "." Koan.Core.PointerLaws "Pointer offset obligations" KoanSpec.Core.PointerLaws (level := 1)}

{includeReadable "." Koan.Core.FloatToIntLaws "Integer conversion obligations" KoanSpec.Core.FloatToIntLaws (level := 1)}

{includeReadable "." Koan.Core.ControlLaws "Control-flow obligations" KoanSpec.Core.ControlLaws (level := 1)}

{includeReadable "." Koan.Core.BranchLaws "Branch obligations" KoanSpec.Core.BranchLaws (level := 1)}

{includeReadable "." Koan.Execution.Morphism "Monad morphisms" KoanSpec.Execution.Morphism (level := 1)}

{includeReadable "." Koan.Execution.ChoiceTree "Choice trees" KoanSpec.Execution.ChoiceTree (level := 1)}

{includeReadable "." Koan.Execution.Modes "Exhaustive, scripted and sampled modes" KoanSpec.Execution.Modes (level := 1)}

{includeReadable "." Koan.Execution.SetRuns "Reading a run path by path" KoanSpec.Execution.SetRuns (level := 1)}

{includeReadable "." Koan.Execution.LeavesAtMost "A run leaves at most its budget" KoanSpec.Execution.LeavesAtMost (level := 1)}

{includeReadable "." Koan.Execution.Monotone "The runs of a function, and fuel monotonicity" KoanSpec.Execution.Monotone (level := 1)}

{includeReadable "." Koan.Execution.ResultMap "Mapping what a run returns" KoanSpec.Execution.ResultMap (level := 1)}

{includeReadable "." Koan.Execution.Environment "The environment of a run" KoanSpec.Execution.Environment (level := 1)}

{includeReadable "." Koan.Execution.Progress "Progress and no stuck path" KoanSpec.Execution.Progress (level := 1)}

{includeReadable "." Koan.Execution.Scoped "Scope along a run" KoanSpec.Execution.Scoped (level := 1)}

{includeReadable "." Koan.Execution.Jumps "Progress with jumps and loops" KoanSpec.Execution.Jumps (level := 1)}

{includeReadable "." Koan.Execution.CallSteps "What a call step needs" KoanSpec.Execution.CallSteps (level := 1)}

{includeReadable "." Koan.Execution.Calls "Progress with calls" KoanSpec.Execution.Calls (level := 1)}

{includeReadable "." Koan.Execution.CallsProgress "A path at every budget, with calls" KoanSpec.Execution.CallsProgress (level := 1)}

{includeReadable "." Koan.Core.Runs "The tracer subset" KoanSpec.Core.Runs (level := 1)}

{includeReadable "." Koan.Core.CallFree "Core functions without calls" KoanSpec.Core.CallFree (level := 1)}

{includeReadable "." Koan.Core.ValidRuns "Core functions with calls" KoanSpec.Core.ValidRuns (level := 1)}

{includeReadable "." Koan.Execution.CallsAt "The callee of a call" KoanSpec.Execution.CallsAt (level := 1)}

{includeReadable "." Koan.Execution.TailsAt "The callee of a tail call" KoanSpec.Execution.TailsAt (level := 1)}

{includeReadable "." Koan.Execution.StepPath "A run of ops, one step at a time" KoanSpec.Execution.StepPath (level := 1)}

{includeReadable "." Koan.Execution.RunPaths "The ways a step goes on" KoanSpec.Execution.RunPaths (level := 1)}

{includeReadable "." Koan.Execution.FuelDown "A run that runs out of fuel, with less fuel" KoanSpec.Execution.FuelDown (level := 1)}

{includeReadable "." Koan.Execution.EnvRefine "Refined environments" KoanSpec.Execution.EnvRefine (level := 1)}

{includeReadable "." KoanRef.MachineSpace "Frame depth and the space promise" KoanSpec.KoanRef.MachineSpace (level := 1)}

{includeReadable "." KoanRef.MachineChain "A chain of tail calls" KoanSpec.KoanRef.MachineChain (level := 1)}

{includeReadable "." KoanRef.MachinePause "The pause of a chain of tail calls" KoanSpec.KoanRef.MachinePause (level := 1)}

{includeReadable "." KoanRef.MachineBound "A whole run under one call that is not a tail call" KoanSpec.KoanRef.MachineBound (level := 1)}

{includeReadable "." KoanRef.ScriptSpace "A chain of tail calls with a world" KoanSpec.KoanRef.ScriptSpace (level := 1)}

{includeReadable "." KoanRef.CallbackSpace "A chain of tail calls under callbacks" KoanSpec.KoanRef.CallbackSpace (level := 1)}

{includeReadable "." Koan.Execution.BlackBox "Calls as black boxes" KoanSpec.Execution.BlackBox (level := 1)}

{includeReadable "." Koan.Execution.RefineUp "Returns and UB, followed back" KoanSpec.Execution.RefineUp (level := 1)}

{includeReadable "." Koan.Execution.CallRefine "A call with hooks, refined" KoanSpec.Execution.CallRefine (level := 1)}

{includeReadable "." Koan.Execution.RefineBudget "Budgets of a run that the source allows" KoanSpec.Execution.RefineBudget (level := 1)}

{includeReadable "." Koan.Execution.RefineDown "Running out of fuel, followed back" KoanSpec.Execution.RefineDown (level := 1)}

{includeReadable "." Koan.Execution.RefineRuns "Refined arguments" KoanSpec.Execution.RefineRuns (level := 1)}

{includeReadable "." Koan.Execution.ReplaceBody "Replacing a body" KoanSpec.Execution.ReplaceBody (level := 1)}

{includeReadable "." Koan.Execution.Replace "Replacing a callee" KoanSpec.Execution.Replace (level := 1)}

{includeReadable "." Koan.Core.CallRefine "Refinement through core calls" KoanSpec.Core.CallRefine (level := 1)}

{includeReadable "." Koan.Execution.Lawful "What the lawful class gives" KoanSpec.Execution.Lawful (level := 1)}

{includeReadable "." Koan.Core.Lawful "The core dialect's poison obligations" KoanSpec.Core.Lawful (level := 1)}

{includeReadable "." Koan.Core.ScalarEffectLaws "Scalar effect obligations" KoanSpec.Core.ScalarEffectLaws (level := 1)}

{includeReadable "." Koan.Core.EffectLaws "The core dialect's effect obligations" KoanSpec.Core.EffectLaws (level := 1)}

{includeReadable "." Koan.Core.EffectUnlawful "A declaration that the obligations reject" KoanSpec.Core.EffectUnlawful (level := 1)}

{includeReadable "." Koan.Core.AddressLaws "The core dialect's addresses and declared allocations" KoanSpec.Core.AddressLaws (level := 1)}

{includeReadable "." Koan.Execution.Summary "Function summaries" KoanSpec.Execution.Summary (level := 1)}

{includeReadable "." Koan.Execution.SummaryLaws "Joins and the walk" KoanSpec.Execution.SummaryLaws (level := 1)}

{includeReadable "." Koan.Execution.SummaryFixpoint "The summary is the least fixpoint" KoanSpec.Execution.SummaryFixpoint (level := 1)}

{includeReadable "." Koan.Execution.SummaryClean "Values with no poison" KoanSpec.Execution.SummaryClean (level := 1)}

{includeReadable "." Koan.Execution.SummarySoundOps "The ops leave out what a summary leaves out" KoanSpec.Execution.SummarySoundOps (level := 1)}

{includeReadable "." Koan.Execution.SummarySound "Function summaries are sound" KoanSpec.Execution.SummarySound (level := 1)}
