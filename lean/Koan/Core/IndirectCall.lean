import Koan.Core.FuncAddr

/-!
# Resolving the callee of an indirect call

The first operand supplies the pointer. The run supplies its own table of
function allocations and tests the selected name against the argument and
result types at this call site. Only offset zero addresses a function entry.
-/

namespace Koan.Core

open Memory

/-- The selected function, or the reason the call has immediate UB. -/
def indirectTarget (L : RunItems) (callable : Name → Bool) : PoisonOr Pointer → Except String Name
  | .poison => .error "indirect call through poison"
  | .value ⟨none, _⟩ => .error "indirect call through a pointer with no provenance"
  | .value ⟨some id, off⟩ =>
    if off != 0 then .error "indirect call through a nonzero offset"
    else match L.functionAt? id with
      | none => .error "indirect call through a non-function allocation"
      | some name => if callable name then .ok name else .error "indirect call signature mismatch"

/-- Every successful pick passed the run's signature test. -/
theorem callable_of_indirectTarget {L : RunItems} {ok : Name → Bool} {p : PoisonOr Pointer}
    {s : Name} (h : indirectTarget L ok p = .ok s) : ok s = true := by
  unfold indirectTarget at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h
  assumption

/-- A successful pick survives a refinement of the selector and an
extension of the set of compatible symbols. -/
theorem indirectTarget_mono {L : RunItems} {ok ok' : Name → Bool}
    (extendsOk : ∀ s, ok s = true → ok' s = true)
    {p q : PoisonOr Pointer} (hp : p.IsRefinedBy q) {s : Name}
    (h : indirectTarget L ok p = .ok s) : indirectTarget L ok' q = .ok s := by
  cases p with
  | poison => cases h
  | value p =>
    cases q with
    | poison => cases hp
    | value q =>
      change p = q at hp
      subst q
      rcases p with ⟨_ | id, off⟩
      · cases h
      · by_cases hz : off = 0
        · subst off
          cases hn : L.functionAt? id with
          | none => simp [indirectTarget, hn] at h
          | some name =>
            by_cases hc : ok name = true
            · simp [indirectTarget, hn, hc] at h
              subst s
              simp [indirectTarget, hn, extendsOk name hc]
            · simp [indirectTarget, hn, hc] at h
        · simp [indirectTarget, hz] at h

/-- A function address and a compatible call signature select exactly the
function of that address. -/
theorem indirectTarget_funcAddr [DialectValidation CoreDialect] (l : DataLayout) (t : SymbolTable CoreDialect) (name : Name)
    {id : AllocId} (h : (RunItems.ofTable l t).func? name = some id)
    (callable : Name → Bool) (hc : callable name = true) :
    indirectTarget (RunItems.ofTable l t) callable (.value (funcAddrValue 0 (some id))) = .ok name := by
  simp [indirectTarget, funcAddrValue, RunItems.ofTable_functionAt l t name h, hc]

end Koan.Core
