import Koan.Execution.TraceCallPath
import Koan.Execution.CallRelation

/-!
# Places of a call that show nothing

What a call does at the places of its callee's signature (#53) may show
acts. A run that enters callee after callee, forever, at the head of each
entry block, shows no step; it shows nothing at all only when the places
show nothing. `HooksSilent` states that: every path of what a call does at
each place of a signature shows no act, whether it goes on or hits UB. The
default hooks show nothing (`HooksSilent.of_default`). The theorems on an
endless chain of calls (`Koan.Execution.TraceChain`) and the cuts of a
traced run that reach one take it.
-/

namespace Koan

variable {B σ α : Type}

/-- Every path of the computation `x`, from every state, shows nothing. -/
def Silent (x : TraceM B σ α) : Prop := ∀ s e, x s e → e.trace = []

/-- A computation that shows nothing relates to anything: `pure` shows
nothing, and a sequence of two that show nothing shows nothing. -/
theorem Silent.bindRelation :
    BindRelation (m := TraceM B σ) (n := TraceM B σ) fun x _ => Silent x where
  pure a := fun s e h => by
    have h : e = .ok (a, [], s) := h
    subst h
    rfl
  bind {α β} {x _ f _} hx hf := fun s e h => by
    rcases (TraceM.bind_apply _ _ _ _).1 h with ⟨a, t, s', e', h₁, h₂, rfl⟩ | ⟨r, t, h₁, rfl⟩
    · have h₁' := hx _ _ h₁
      rw [TraceEnd.trace_after, hf a _ _ h₂]
      simpa [TraceEnd.trace] using h₁'
    · simpa [TraceEnd.trace] using hx _ _ h₁

variable (B σ) in
/-- What a call does at each place of a signature shows nothing, on any
path, from any state. -/
abbrev HooksSilent (d : Dialect) [TyDenote d.Ty] [DialectSignature d]
    [DialectDenote d (TraceM B σ)] : Prop :=
  HooksRelated d (m := TraceM B σ) (n := TraceM B σ) fun x _ => Silent x

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d]

/-- The default hooks show nothing. -/
theorem HooksSilent.of_default [DialectDenote d (TraceM B σ)]
    (h : HooksDefault d (TraceM B σ)) : HooksSilent B σ d :=
  HooksRelated.of_default Silent.bindRelation h h

open Memory

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq d.Ty] [DialectDenote d (TraceM B (TraceState Mem unit))]

/-- The places of a whole signature show nothing, when each does. -/
theorem HooksSilent.places (h : HooksSilent B (TraceState Mem unit) d) :
    (∀ (ass : List (List Attr)) (ts : List d.Ty),
      Silent (resultSlots (m := TraceM B (TraceState Mem unit)) ass ts)) ∧
    (∀ (ass : List (List Attr)) (vs : List (DVal d)),
      Silent (enterArgs (m := TraceM B (TraceState Mem unit)) ass vs)) ∧
    ∀ (ass : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)),
      Silent (leaveResults (m := TraceM B (TraceState Mem unit)) ass slots vs) :=
  ⟨fun ass ts => h.resultSlots Silent.bindRelation ass ts,
    fun ass vs => h.enterArgs Silent.bindRelation ass vs,
    fun ass slots vs => h.leaveResults Silent.bindRelation ass slots vs⟩

end Koan
