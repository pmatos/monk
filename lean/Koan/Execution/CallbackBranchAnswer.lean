import Koan.Execution.CallbackFollowBranch
import Koan.Execution.CallbackContracts

/-!
# The branch's second move: answering with a callback

Where a waiting pair's world answers with a callback and the source's
selection's entry condition holds, the pair becomes the callback's body:
the branch of the body starts at the entry the conditions' `invites`
supplies (`EntryFor`), or at an unchanged function's `Entry`.

A callback whose function is the unchanged one enters the same body from
environments that refine each other; the body's ops without a callee need
the dialect's monotonicity, as for any frame.
-/

namespace Koan.CallInteraction

open Memory
open Koan.CallbackWorld

variable {N : Type} [DecidableEq N] {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty]
  [DialectSignature d] [DialectCall d] [DialectEffects d] [DialectTrace d]
  [TyRefinement d.Ty] {lay : N → MemLayout}
  [DialectDenote d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))]
  {respond : Respond d (TraceM (Step (Acts d)) (TraceState N (unitsOf lay)))}
  {src tgt : Module d} {G : Guarded d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)}

/-- A callback of an unchanged function, whose entry condition holds,
starts the branch of the callback's body. -/
theorem CCfg.Branch.stepCallback
    {g : Func d} {vs vs' : List (DVal d)} {s₁ s₁' : TraceState N (unitsOf lay)}
    (entry : Entry G g vs s₁ vs' s₁') (hvs : vs ⊑ vs') (hs : s₁ ⊑ s₁')
    {body : List (Operation d)} {envb envb' : Env d}
    (h : g.enter vs = .ok (body, envb)) (h' : g.enter vs' = .ok (body, envb'))
    (hops : ∀ o ∈ body, callee? o.op = none →
      OpTraceMonotone (B := Step (Acts d)) (σ := TraceState N (unitsOf lay)) o.op) :
    CCfg.Branch (respond := respond) src tgt G gate mStart mStop mStart' mStop'
      (.run g envb body {s₁ with mem := s₁.mem.enter})
      (.run g envb' body {s₁' with mem := s₁'.mem.enter}) :=
  { followed := ⟨.entry entry hvs hs h h', fun hc o hmem hc' => by cases hc; exact hops o hmem hc'⟩
    origin := fun h _ => by cases h }

/-- The same, from the entry condition `Conditions.invites` supplies: an
unchanged function's entry. -/
theorem CCfg.Branch.stepCallbackFor
    {atCall : ReplacedAt d N (unitsOf lay)} {rename : Func d → Func d}
    {g : Func d} {vs vs' : List (DVal d)} {s₁ s₁' : TraceState N (unitsOf lay)}
    (entry : Koan.CallbackWorld.EntryFor lay G atCall rename g vs s₁ vs' s₁')
    (same : g = rename g) (hvs : vs ⊑ vs') (hs : s₁ ⊑ s₁')
    {body : List (Operation d)} {envb envb' : Env d}
    (h : g.enter vs = .ok (body, envb)) (h' : g.enter vs' = .ok (body, envb'))
    (hops : ∀ o ∈ body, callee? o.op = none →
      OpTraceMonotone (B := Step (Acts d)) (σ := TraceState N (unitsOf lay)) o.op) :
    CCfg.Branch (respond := respond) src tgt G gate mStart mStop mStart' mStop'
      (.run g envb body {s₁ with mem := s₁.mem.enter})
      (.run g envb' body {s₁' with mem := s₁'.mem.enter}) :=
  { followed := ⟨.entryFor entry same hvs hs h h', fun hc o hmem hc' => by cases hc; exact hops o hmem hc'⟩
    origin := fun h _ => by cases h }

end Koan.CallInteraction
