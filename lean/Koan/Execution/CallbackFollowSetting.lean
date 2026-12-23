import Koan.Execution.CallbackFollowEnter
import Koan.Execution.CallbackAnswers

/-!
# What following a run with callbacks assumes

The source follows the target's branch move by move, or block by block,
under the assumptions of `completed_refines`, gathered in `Setting`: the
laws of what a call does at the places of a signature (#53), the default at
the places of the function that runs and of both modules' functions where
a tail call may reach a black box (#293), the `Conditions` and
`Tables` of the replacement, the same external declarations in both
modules, so that a marked one frames its call in both (#353), the black
boxes, the eligible functions, which
include every function the source can call and run ordinary ops, the callee
bodies' local contract (`Setting.bodies`), and the pace and finiteness of
the marked rules.

Along the way the source's frame runs an eligible function, from one of its
blocks or the rest of one (`Framed`).
-/

namespace Koan.CallbackWorld

open Memory CallInteraction

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectCall d] [DialectEffects d] [DialectTrace d] [DialectValidation d]
  [TyRefinement d.Ty] [TyPointers d.Ty] {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : Nat → N) (ρ : DialectEffects.Mem d → N) (items : RunItems)
  (surface : Surface d (DialectTrace.Event d) (DialectTrace.Answer d)) (access : Permissions d)

/-- The assumptions under which the source follows a target's run with
callbacks. -/
structure Setting (G : Guarded d N (unitsOf lay)) (atCall : ReplacedAt d N (unitsOf lay))
    (gate : PhasesAt d N (unitsOf lay)) (src tgt : Module d) (rename : Func d → Func d)
    (eligible : Func d → Prop) : Prop where
  hooks : CallbackHooksLaws lay ρ items
  h293 : (letI := markedOps (d := d) lay ρ items
      src.HooksDefaultOn₂ (TraceM (Step (Acts d)) (TraceState N (unitsOf lay))) tgt) ∨
    ∀ g, (∃ sym, src.func? sym = some g) → g = rename g
  guards : Conditions lay names ρ items surface access G atCall gate src tgt rename
  tables : Tables access rename src tgt
  decs : ∀ sym ts rs, src.declares sym ts rs = tgt.declares sym ts rs
  admit : ∀ ts rs sym, src.callable ts rs sym = true → tgt.callable ts rs sym = true
  externs : ∀ sym ts rs, src.externOf? sym ts rs = tgt.externOf? sym ts rs
  mono : surface.Monotone
  refl : ∀ vs : List (DVal d), vs ⊑ vs
  boxes : BlackBoxes lay names ρ items surface access src tgt rename atCall
  called : ∀ sym g, src.func? sym = some g → eligible g
  ordinary : ∀ g, eligible g → ∀ block ∈ g.blocks, Ordinary lay ρ items block.body
  bodies : ∀ g args a args' b, (∃ sym, src.func? sym = some g) → args ⊑ args' → a ⊑ b →
    EntryFor lay ρ items G atCall rename g args a args' b → ∀ k out,
    (enterBody lay names ρ items surface access tgt k (rename g) args').run b out →
    TAllowed (fun m => (enterBody lay names ρ items surface access src m g args).run a) out
  hone : letI := markedOps (d := d) lay ρ items
    OneStep (markedResponse (d := d) lay names surface access)
  hfin : letI := markedOps (d := d) lay ρ items
    Finite (markedResponse (d := d) lay names surface access)

/-- A source frame runs an eligible function, from ordinary ops: ops that
run by their own rule monotonically and pick their callees monotonically. -/
def Framed (eligible : Func d → Prop) (c : CCfg d N (unitsOf lay)) : Prop :=
  ∀ f env os s, c = .run f env os s → eligible f ∧ Ordinary lay ρ items os

variable {lay names ρ items surface access}
variable {G : Guarded d N (unitsOf lay)} {atCall : ReplacedAt d N (unitsOf lay)}
  {gate : PhasesAt d N (unitsOf lay)} {src tgt : Module d} {rename : Func d → Func d}
  {eligible : Func d → Prop}

omit [DecidableEq d.Ty] [DialectValidation d] [TyPointers d.Ty] in
/-- The rest of ordinary ops is ordinary. -/
theorem Ordinary.tail {o : Operation d} {os : List (Operation d)}
    (h : Ordinary lay ρ items (o :: os)) : Ordinary lay ρ items os :=
  fun o' ho' => h o' (List.mem_cons_of_mem _ ho')

/-- The site of every call of a guarded frame. -/
theorem Setting.site
    (hs : Setting lay names ρ items surface access G atCall gate src tgt rename eligible)
    {n : Nat} {f : Func d} {env env' : Env d} {o : Operation d} {os : List (Operation d)}
    {s t : TraceState N (unitsOf lay)} (paired : G ⟨f, env, o :: os, s⟩ ⟨f, env', o :: os, t⟩) :
    letI := markedOps (d := d) lay ρ items
    Site (markedResponse (d := d) lay names surface access) src tgt n env env' o s t :=
  hs.guards.site lay names ρ items surface access hs.tables hs.decs hs.hooks.monotone hs.externs
    hs.mono hs.refl paired fun g args a args' b hg hargs hab hentry k _ out =>
      hs.bodies g args a args' b hg hargs hab hentry k out

/-- A frame that the source enters at a function it can call is framed. -/
theorem Setting.framed_entry
    (hs : Setting lay names ρ items surface access G atCall gate src tgt rename eligible)
    {g : Func d} {vs : List (DVal d)} {body : List (Operation d)} {genv env : Env d}
    {s : TraceState N (unitsOf lay)} (hg : ∃ sym, src.func? sym = some g)
    (hen : g.enter vs = .ok (body, genv)) :
    Framed lay ρ items eligible (.run g env body s) := by
  rintro f env' os s' h
  cases h
  obtain ⟨sym, hg⟩ := hg
  have helig := hs.called sym g hg
  obtain ⟨e, he, -, -, hp⟩ := Func.enter_eq_ok hen
  cases hp
  exact ⟨helig, hs.ordinary g helig e (List.mem_of_head? he)⟩

/-- A source frame that the guard pairs with a target's entry of a function
that the source can call is framed. -/
theorem Setting.framed_guard
    (hs : Setting lay names ρ items surface access G atCall gate src tgt rename eligible)
    {c₁ : CCfg d N (unitsOf lay)} {g : Func d} {vs : List (DVal d)} {body : List (Operation d)}
    {genv genv' : Env d} {s' : TraceState N (unitsOf lay)}
    (hgd : CCfg.Guard G gate c₁ (.run g genv' body s')) (hg : ∃ sym, src.func? sym = some g)
    (hen : g.enter vs = .ok (body, genv)) :
    Framed lay ρ items eligible c₁ := by
  cases hgd with
  | run matched _ =>
    obtain ⟨hf, hos, -, -⟩ := matched
    dsimp only at hf hos
    subst hf hos
    exact hs.framed_entry hg hen

/-- A frame of a guarded pair whose source is framed stays framed after a
jump to a block of its function. -/
theorem Setting.framed_block
    (hs : Setting lay names ρ items surface access G atCall gate src tgt rename eligible)
    {f : Func d} {env : Env d} {b : Block d} {s : TraceState N (unitsOf lay)}
    (helig : eligible f) (hb : b ∈ f.blocks) :
    Framed lay ρ items eligible (.run f env b.body s) := by
  rintro f' env' os s' h
  cases h
  exact ⟨helig, hs.ordinary f helig b hb⟩

omit [DecidableEq d.Ty] [DialectValidation d] [TyPointers d.Ty] in
/-- A frame with the function and ops of a framed frame is framed. -/
theorem Framed.of_matched {f : Func d} {env₁ : Env d} {os : List (Operation d)}
    {s₁ : TraceState N (unitsOf lay)} (helig : eligible f) (hos : Ordinary lay ρ items os) :
    Framed lay ρ items eligible (.run f env₁ os s₁) := by
  rintro f' env' os' s' h
  cases h
  exact ⟨helig, hos⟩

omit [DecidableEq d.Ty] [DialectValidation d] [TyPointers d.Ty] in
/-- A marked call waiting inside its frame is framed. -/
theorem Framed.framed {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {name : Name} {ts : List d.Ty} {as : List (List Attr)} {slots : List (Option (DVal d))}
    {phase : CallBoundary d} {s : TraceState N (unitsOf lay)} :
    Framed lay ρ items eligible (.framed f env o os name ts as slots phase s) := by
  rintro f' env' os' s' h
  cases h

omit [DecidableEq d.Ty] [DialectValidation d] [TyPointers d.Ty] in
/-- A waiting configuration is framed. -/
theorem Framed.wait {f : Func d} {env : Env d} {o : Operation d} {os : List (Operation d)}
    {name : Name} {ts : List d.Ty} {phase : CallBoundary d} {s : TraceState N (unitsOf lay)} :
    Framed lay ρ items eligible (.wait f env o os name ts phase s) := by
  rintro f' env' os' s' h
  cases h

end Koan.CallbackWorld
