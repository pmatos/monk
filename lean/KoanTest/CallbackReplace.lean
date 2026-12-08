import Koan.Execution.CallbackObservedEnds
import KoanRef.RunWorld

/-! A changed function can be reached only through a declaration. Its return
belongs to that same call even when the caller ignores the world result. -/

namespace KoanTest.CallbackReplace

open Koan KoanRef

local instance : Gpu.WorkItem := .single

private def instr (op : Core.Op) (results : List (Name × CoreGpu.Ty) := []) (args : List Name := []) : Operation CoreGpu :=
  {results,op := .inl op,operands := args,succs := [],regions := [],loc := 0}

private def region (ops : List (Operation CoreGpu)) : Region CoreGpu :=
  {blocks := [{label := "entry",params := [],body := ops}]}

private def callbackBody (n : BitVec 8) :=
  region [instr (.const 8 n) [("v",.inl (.int 8))],instr (.ret [.int 8]) [] ["v"]]

private def callback : Func CoreGpu := {name := "cb",params := [],results := [.inl (.int 8)],body := callbackBody 3}
private def caller : Func CoreGpu := {name := "root",params := [],results := [],body := region [
  instr (.call "outside" [] []),instr (.ret [])]}
private def src : Module CoreGpu :=
  {items := [.func caller,.func callback,.extern {name := "outside",params := [],results := []}],locs := []}
private def tgt := src.replaceBody "cb" (callbackBody 4)
private def rights : CallbackWorld.Permissions CoreGpu := ⟨fun f => f.name == "cb",fun _ => false⟩
private theorem src_unmarked : src.Unmarked := by
  intro i hi e he
  simp only [src, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · simp [Item.extern?] at he
  · simp [Item.extern?] at he
  · simp [Item.extern?] at he
    subst he
    rfl

private theorem tgt_unmarked : tgt.Unmarked :=
  Module.replaceBody_unmarked src_unmarked "cb" (callbackBody 4)

private def words : List CallbackCalls.Raw := [⟨some "cb",⟨[],[]⟩⟩,⟨none,⟨[],[]⟩⟩]
private def reported (m : Module CoreGpu) := (CallbackCalls.run m rights caller .nil 4 words (.scripted []) "root").out
private def grant : Gpu.Callback.Phases := ⟨.inl (.inl (.call "outside" [] [])),.inr ⟨⟨[],[]⟩,"cb"⟩⟩
private def returned (n : BitVec 8) : Gpu.Callback.Phases :=
  ⟨.inr ⟨[⟨.inl (.int 8),PoisonOr.value n⟩],[]⟩,.inl (.inl ([],[]))⟩

private def tree (m : Module CoreGpu) := CallbackCalls.entry m rights caller .nil 4 words

private def observed (m : Module CoreGpu) := CallbackWorld.observedRuns m.layout.entry id Gpu.memName m.runItems
  Gpu.Callback.surface rights id m caller .nil

private theorem actual {m : Module CoreGpu} {n : BitVec 8} (hU : m.Unmarked)
    (path : ∃ endState, (tree m).toSet (.ok (.done (.ok (.ret endState)) [grant,returned n]))) :
    ∃ endState, traceObservable (observed m) (.ret [grant,returned n] endState) := by
  obtain ⟨endState,yes⟩ := path
  obtain ⟨marked,ran,htr⟩ := (CallbackCalls.entry_admitted m hU rights caller .nil 4 words yes).1
  exact ⟨endState,4,marked,ran,htr⟩

private def retTrace {m} : ChoiceTree Core.Op (Gpu.WorldPath Gpu.Callback.Phases (Gpu.RunEnd m)) → Option (List Gpu.Callback.Phases)
  | .pure (.done (.ok (.ret _)) tr) => some tr
  | _ => none

private theorem traced_return {m : Module CoreGpu} {n : BitVec 8} (hU : m.Unmarked)
    (h : retTrace (tree m) = some [grant,returned n]) :
    ∃ endState, traceObservable (observed m) (.ret [grant,returned n] endState) := by
  apply actual hU
  generalize eq : tree m = t at h ⊢
  cases t with
  | pure p =>
    cases p with
    | misfit => cases h
    | done how tr =>
      cases how with
      | error => cases h
      | ok outcome =>
        cases outcome with
        | ub | fuelExhausted => cases h
        | ret v =>
          change some tr = some _ at h
          cases h
          exact ⟨v,rfl⟩
  | ub | noOutcome | choose => cases h

set_option maxRecDepth 10000 in
example : ∃ endState, traceObservable (observed src) (.ret [grant,returned 3] endState) := by
  apply traced_return src_unmarked
  apply Eq.trans (congrArg (retTrace (m := src)) (CallbackCalls.entry_eq src src_unmarked rights caller .nil 4 words).symm)
  cbv

set_option maxRecDepth 10000 in
example : ∃ endState, traceObservable (observed tgt) (.ret [grant,returned 4] endState) := by
  apply traced_return tgt_unmarked
  apply Eq.trans (congrArg (retTrace (m := tgt)) (CallbackCalls.entry_eq tgt tgt_unmarked rights caller .nil 4 words).symm)
  cbv

-- The two runs differ in the callback's return, 3 against 4, and each
-- report ends with the same empty answer from the world. The returns are
-- defined and neither refines the other. The examples above hide the end
-- states, so they do not show that no source observation refines the target's.
example : ¬ returned 3 ⊑ returned 4 := by
  rintro ⟨h,_⟩
  cases h with
  | inr h =>
    obtain ⟨types,vals⟩ := h.1.1
    have nums : (3 : BitVec 8) = 4 := vals
    exact absurd nums (by decide)

example : ¬ returned 4 ⊑ returned 3 := by
  rintro ⟨h,_⟩
  cases h with
  | inr h =>
    obtain ⟨types,vals⟩ := h.1.1
    have nums : (4 : BitVec 8) = 3 := vals
    exact absurd nums (by decide)

#guard (reported src).contains r##""returned":{"values":[{"type":"i8","value":"3"}],"seen":[]}}],"answer":{"values":[],"actions":[]}"##
#guard (reported tgt).contains r##""returned":{"values":[{"type":"i8","value":"4"}],"seen":[]}}],"answer":{"values":[],"actions":[]}"##

end KoanTest.CallbackReplace
