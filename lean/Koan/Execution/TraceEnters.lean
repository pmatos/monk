import Koan.Execution.TraceHookSteps
import Koan.Execution.TraceTailsAt

/-!
# A traced call enters its callee

A traced call reaches its callee's ops after what it does at the places of
the callee's signature (#53): each result gets its slot, a frame is entered,
and the callee receives its arguments (`Func.TEnters`). A tail call leaves
its caller's frame, enters a fresh one, and the callee receives its
arguments (`Func.TTailEnters`). Each shows its acts and ends in a traced
state from which the callee's ops run, on its environment of the arguments
it received.

The paths of a call that run out of fuel, or hit UB in its callee's ops,
are those of the callee's ops after its entry (`Func.traceCall_exh_iff`,
`Func.traceCall_of_enters_ub`), and so for a tail call
(`Func.traceTail_exh_iff`, `Func.traceTail_of_enters_ub`). With hooks that
show no step, an entry shows none (`Func.TEnters.ticks`); with hooks that
show nothing, it shows nothing (`Func.TEnters.silent`); with the default
hooks at the callee's places, it is the entry of a frame with the callee's
environment of `Func.enter` (`Func.TEnters.eq_default`), so calls enter such
callees in one way (`EntersOnce.of_default`).
-/

namespace Koan

open Memory

variable {B : Type} {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d]
  [DialectDenote d (TraceM B (TraceState Mem unit))]

variable (B) in
/-- A call of `g` on `args`, from the traced state `s`, gives each result its
slot, enters a frame and gives the callee its arguments, after the acts `t`,
in the traced state `s'`, with the callee's environment `env`. -/
def Func.TEnters (g : Func d) (args : List (DVal d)) (s : TraceState Mem unit) (t : List B)
    (s' : TraceState Mem unit) (env : Env d) : Prop :=
  ∃ slots t₁ s₁ args' t₂,
    resultSlots (m := TraceM B (TraceState Mem unit)) g.resultAttrsAll g.results s
      (.ok (slots, t₁, s₁)) ∧
    enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
      { s₁ with mem := s₁.mem.enter } (.ok (args', t₂, s')) ∧
    env = g.bindParams args' ∧ t = t₁ ++ t₂

variable (B) in
/-- A tail call of `g` on `args`, from the traced state `s`, leaves its
caller's frame, enters a fresh one and gives the callee its arguments, after
the acts `t`, in the traced state `s'`, with the callee's environment `env`. -/
def Func.TTailEnters (g : Func d) (args : List (DVal d)) (s : TraceState Mem unit) (t : List B)
    (s' : TraceState Mem unit) (env : Env d) : Prop :=
  ∃ args', enterArgs (m := TraceM B (TraceState Mem unit)) g.paramAttrsAll args
      { s with mem := s.mem.exit.enter } (.ok (args', t, s')) ∧ env = g.bindParams args'

variable (B Mem unit d) in
/-- Calls enter their callees in one way: two entries of a call, or of a tail
call, on the same arguments and state end in the same state and
environment. -/
def EntersOnce : Prop :=
  (∀ {g : Func d} {args : List (DVal d)} {s : TraceState Mem unit} {t t' : List B}
      {s₁ s₁' : TraceState Mem unit} {env env' : Env d},
    Func.TEnters B g args s t s₁ env → Func.TEnters B g args s t' s₁' env' →
      s₁ = s₁' ∧ env = env') ∧
  ∀ {g : Func d} {args : List (DVal d)} {s : TraceState Mem unit} {t t' : List B}
      {s₁ s₁' : TraceState Mem unit} {env env' : Env d},
    Func.TTailEnters B g args s t s₁ env → Func.TTailEnters B g args s t' s₁' env' →
      s₁ = s₁' ∧ env = env'

variable [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))]
  {M : Module d} {n : Nat} {g : Func d} {args : List (DVal d)} {body : List (Operation d)}
  {s : TraceState Mem unit}

/-- A traced call runs out of fuel exactly where its callee's ops do, after
its entry, its frame left. -/
theorem Func.traceCall_exh_iff {mt : List B} {s' : TraceState Mem unit} :
    Func.traceCall B M n g args body s (.ok (.ok .fuelExhausted, mt, s')) ↔
      ∃ t s₁ env mt₁ s₂, Func.TEnters B g args s t s₁ env ∧
        Func.traceOps B M n g env body s₁ (.ok (.ok .fuelExhausted, mt₁, s₂)) ∧
        mt = t ++ mt₁ ∧ s' = { s₂ with mem := s₂.mem.exit } := by
  rw [Func.traceCall_iff]
  constructor
  · intro h
    generalize hE : (Except.ok (Except.ok Result.fuelExhausted, mt, s') :
      TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))) = E at h
    cases h with
    | slotUB => cases hE
    | enterUB => cases hE
    | leaveUB => cases hE
    | ret => cases hE
    | @body slots t₁ s₁ args' t₂ s₂ e hs he hr hne =>
      rcases e with ⟨_, _⟩ | ⟨y, t₃, s₃⟩
      · cases hE
      simp only [TraceEnd.after, Except.map, Except.ok.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl, rfl⟩ := hE
      exact ⟨_, _, _, _, _, ⟨slots, t₁, s₁, args', t₂, hs, he, rfl, rfl⟩, hr,
        (List.append_assoc _ _ _).symm, rfl⟩
  · rintro ⟨t, s₁, env, mt₁, s₂, ⟨slots, t₁, s₃, args', t₂, hs, he, rfl, rfl⟩, hr, rfl, rfl⟩
    have := Func.TCallPath.body (M := M) (n := n) (body := body) hs he hr
      (fun _ _ _ h => nomatch h)
    simpa [TraceEnd.after, Except.map, List.append_assoc] using this

/-- A traced call with no fuel does not return. -/
theorem Func.traceCall_zero_ne_ret {p : List (DVal d) × Nat} {t : List B}
    {s' : TraceState Mem unit} : ¬ Func.traceCall B M 0 g args body s (.ok (.ok (.ret p), t, s')) := by
  intro h
  generalize hE : (Except.ok (Except.ok (Result.ret p), t, s') :
    TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))) = E at h
  cases Func.traceCall_iff.1 h with
  | slotUB => cases hE
  | enterUB => cases hE
  | leaveUB => cases hE
  | ret _ _ hr => cases Func.traceOps_zero.1 hr
  | body _ _ hr =>
    cases Func.traceOps_zero.1 hr
    cases hE

/-- UB of a callee's ops, after its entry, is UB of the call. -/
theorem Func.traceCall_of_enters_ub {t : List B} {s₁ : TraceState Mem unit} {env : Env d}
    {r : String} {mt : List B} (hE : Func.TEnters B g args s t s₁ env)
    (h : Func.traceOps B M n g env body s₁ (.error (r, mt))) :
    Func.traceCall B M n g args body s (.error (r, t ++ mt)) := by
  obtain ⟨slots, t₁, s₂, args', t₂, hs, he, rfl, rfl⟩ := hE
  have := Func.TCallPath.body (M := M) (n := n) (body := body) hs he h (fun _ _ _ h => nomatch h)
  rw [Func.traceCall_iff]
  simpa [TraceEnd.after, Except.map, List.append_assoc] using this

/-- A traced tail call runs out of fuel exactly where its callee's ops do,
after its entry. -/
theorem Func.traceTail_exh_iff {mt : List B} {s' : TraceState Mem unit} :
    Func.traceTail B M n g args body s (.ok (.ok .fuelExhausted, mt, s')) ↔
      ∃ t s₁ env mt₁, Func.TTailEnters B g args s t s₁ env ∧
        Func.traceOps B M n g env body s₁ (.ok (.ok .fuelExhausted, mt₁, s')) ∧ mt = t ++ mt₁ := by
  rw [Func.traceTail_iff]
  constructor
  · rintro (⟨r, t, -, h⟩ | ⟨args', t₁, s₁, e₁, he, hr, h⟩)
    · cases h
    rcases e₁ with ⟨_, _⟩ | ⟨y, t₃, s₃⟩
    · cases h
    simp only [TraceEnd.after, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, ⟨args', he, rfl⟩, hr, rfl⟩
  · rintro ⟨t, s₁, env, mt₁, ⟨args', he, rfl⟩, hr, rfl⟩
    exact .inr ⟨args', t, s₁, _, he, hr, rfl⟩

/-- UB of a tail callee's ops, after its entry, is UB of the tail call. -/
theorem Func.traceTail_of_enters_ub {t : List B} {s₁ : TraceState Mem unit} {env : Env d}
    {r : String} {mt : List B} (hE : Func.TTailEnters B g args s t s₁ env)
    (h : Func.traceOps B M n g env body s₁ (.error (r, mt))) :
    Func.traceTail B M n g args body s (.error (r, t ++ mt)) := by
  obtain ⟨args', he, rfl⟩ := hE
  exact Func.traceTail_iff.2 (.inr ⟨args', t, s₁, _, he, h, rfl⟩)

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] [DecidableEq Mem] [DecidableEq d.Ty] in
/-- With the default hooks at the callee's places, a call's entry shows
nothing and enters a frame, with the callee's environment of its
arguments. -/
theorem Func.TEnters.eq_default (hg : g.HooksDefaultAt (TraceM B (TraceState Mem unit)))
    {t : List B} {s₁ : TraceState Mem unit} {env : Env d} (h : Func.TEnters B g args s t s₁ env) :
    t = [] ∧ s₁ = { s with mem := s.mem.enter } ∧ env = g.bindParams args := by
  obtain ⟨slots, t₁, s₂, args', t₂, hs, he, rfl, rfl⟩ := h
  obtain ⟨os, hos⟩ := resultSlots_eq_at g.resultAttrsAll hg.resultSlot g.results
  rw [hos] at hs
  have hs : _ = _ := hs
  cases hs
  rw [enterArgs_eq_at _ hg.enterArg] at he
  have he : _ = _ := he
  cases he
  exact ⟨rfl, rfl, rfl⟩

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] [DecidableEq Mem] [DecidableEq d.Ty] in
/-- With the default hooks at the callee's places, a call enters a frame,
showing nothing, with the callee's environment of its arguments. -/
theorem Func.TEnters.default (hg : g.HooksDefaultAt (TraceM B (TraceState Mem unit))) :
    Func.TEnters B g args s [] { s with mem := s.mem.enter } (g.bindParams args) := by
  obtain ⟨os, hos⟩ := resultSlots_eq_at g.resultAttrsAll hg.resultSlot g.results
  refine ⟨os, [], s, args, [], ?_, ?_, rfl, rfl⟩
  · rw [hos]; rfl
  · rw [enterArgs_eq_at _ hg.enterArg]; rfl

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] [DecidableEq d.Ty] in
/-- With the default hooks at the callee's places, a tail call's entry shows
nothing and replaces its caller's frame, with the callee's environment of
its arguments. -/
theorem Func.TTailEnters.eq_default (hg : g.HooksDefaultAt (TraceM B (TraceState Mem unit)))
    {t : List B} {s₁ : TraceState Mem unit} {env : Env d}
    (h : Func.TTailEnters B g args s t s₁ env) :
    t = [] ∧ s₁ = { s with mem := s.mem.exit.enter } ∧ env = g.bindParams args := by
  obtain ⟨args', he, rfl⟩ := h
  rw [enterArgs_eq_at _ hg.enterArg] at he
  have he : _ = _ := he
  cases he
  exact ⟨rfl, rfl, rfl⟩

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] [DecidableEq d.Ty] in
/-- With the default hooks at the callee's places, a tail call replaces its
caller's frame, showing nothing, with the callee's environment of its
arguments. -/
theorem Func.TTailEnters.default (hg : g.HooksDefaultAt (TraceM B (TraceState Mem unit))) :
    Func.TTailEnters B g args s [] { s with mem := s.mem.exit.enter } (g.bindParams args) :=
  ⟨args, by rw [enterArgs_eq_at _ hg.enterArg]; rfl, rfl⟩

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] [DecidableEq d.Ty] in
/-- With the default hooks, calls enter their callees in one way. -/
theorem EntersOnce.of_default [hd : HooksDefault d (TraceM B (TraceState Mem unit))] :
    EntersOnce B Mem unit d :=
  ⟨fun h h' => by
    obtain ⟨_, rfl, rfl⟩ := h.eq_default (hd.at _)
    obtain ⟨_, rfl, rfl⟩ := h'.eq_default (hd.at _)
    exact ⟨rfl, rfl⟩,
   fun h h' => by
    obtain ⟨_, rfl, rfl⟩ := h.eq_default (hd.at _)
    obtain ⟨_, rfl, rfl⟩ := h'.eq_default (hd.at _)
    exact ⟨rfl, rfl⟩⟩

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] [DecidableEq Mem] in
/-- With hooks that show nothing, a call's entry shows nothing. -/
theorem Func.TEnters.silent (hooks : HooksSilent B (TraceState Mem unit) d) {t : List B}
    {s₁ : TraceState Mem unit} {env : Env d} (h : Func.TEnters B g args s t s₁ env) : t = [] := by
  obtain ⟨slots, t₁, s₂, args', t₂, hs, he, rfl, rfl⟩ := h
  have hp := HooksSilent.places hooks
  have h₁ := hp.1 _ _ _ _ hs
  have h₂ := hp.2.1 _ _ _ _ he
  simp only [TraceEnd.trace] at h₁ h₂
  rw [h₁, h₂]
  rfl

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- With hooks that show nothing, a tail call's entry shows nothing. -/
theorem Func.TTailEnters.silent (hooks : HooksSilent B (TraceState Mem unit) d) {t : List B}
    {s₁ : TraceState Mem unit} {env : Env d} (h : Func.TTailEnters B g args s t s₁ env) :
    t = [] := by
  obtain ⟨args', he, rfl⟩ := h
  have := (HooksSilent.places hooks).2.1 _ _ _ _ he
  simpa [TraceEnd.trace] using this

variable {A : Type} [DialectDenote d (TraceM (Step A) (TraceState Mem unit))]

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] [DecidableEq Mem] in
/-- With hooks that show no step, a call's entry shows none. -/
theorem Func.TEnters.ticks (hooks : HooksNoStep A (TraceState Mem unit) d) {t : List (Step A)}
    {s₁ : TraceState Mem unit} {env : Env d} (h : Func.TEnters (Step A) g args s t s₁ env) :
    Step.ticks t = 0 := by
  obtain ⟨slots, t₁, s₂, args', t₂, hs, he, rfl, rfl⟩ := h
  have hp := HooksNoStep.places hooks
  have h₁ := hp.1 _ _ _ _ hs
  have h₂ := hp.2.1 _ _ _ _ he
  simp only [TraceEnd.trace] at h₁ h₂
  rw [Step.ticks_append, h₁, h₂]

omit [DialectCall d] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- With hooks that show no step, a tail call's entry shows none. -/
theorem Func.TTailEnters.ticks (hooks : HooksNoStep A (TraceState Mem unit) d) {t : List (Step A)}
    {s₁ : TraceState Mem unit} {env : Env d} (h : Func.TTailEnters (Step A) g args s t s₁ env) :
    Step.ticks t = 0 := by
  obtain ⟨args', he, rfl⟩ := h
  have := (HooksNoStep.places hooks).2.1 _ _ _ _ he
  simpa [TraceEnd.trace] using this

/-! # The steps a call takes before its callee's -/

variable [DialectExtCall d (TraceM (Step A) (TraceState Mem unit))]

omit [DecidableEq Mem] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- The acts of a call before its callee show as many steps as the call
takes before its callee's, when every path of every op shows exactly one
step: none for a callee that its op names, the step of the rule that picks
the callee otherwise. -/
theorem Func.TCallsAt.ticks {o : Operation d}
    {args : HVector toType (sig o.op)} {s s₁ : TraceState Mem unit} {n n' : Nat} {sym : Name}
    {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)}
    (h : Func.TCallsAt M o args s n sym ts cargs n' t₀ s₁)
    (hone : OpsOneStep d A (TraceState Mem unit)) : Step.ticks t₀ = n - n' := by
  cases h with
  | fixed _ => simp [Step.ticks]
  | picked _ hs =>
    have := hone.2.2 _ _ _ _ _ hs
    simp only [TraceEnd.trace] at this
    omega

omit [DecidableEq Mem] [DialectExtCall d (TraceM B (TraceState Mem unit))] in
/-- The acts of a tail call before its callee show as many steps as it
takes before its callee's, when every path of every op shows exactly one
step. -/
theorem Func.TTailsAt.ticks {f : Func d} {o : Operation d}
    {args : HVector toType (sig o.op)} {s s₁ : TraceState Mem unit} {n n' : Nat} {sym : Name}
    {ts : List d.Ty} {cargs : HVector toType ts} {t₀ : List (Step A)}
    (h : Func.TTailsAt M f o args s n sym ts cargs n' t₀ s₁)
    (hone : OpsOneStep d A (TraceState Mem unit)) : Step.ticks t₀ = n - n' := by
  cases h with
  | fixed _ => simp [Step.ticks]
  | picked _ hs =>
    have := hone.2.2 _ _ _ _ _ hs
    simp only [TraceEnd.trace] at this
    omega

end Koan
