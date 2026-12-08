import Koan.Execution.TraceStepPaths
import Koan.Execution.TraceCallPath

/-!
# More fuel, in the traced layer

A traced run with more fuel takes the same paths as one with less, further
(`Koan.Execution.TraceTruncate` cuts a path down to less fuel). Going up is
simpler, and holds in every traced layer: with `j` more steps of fuel, from
the same environment and traced state,

* each return of a run of ops is a return with the same values, acts and
  traced state, that leaves `j` more steps;
* each UB is UB after the same acts.

The proof follows the ways a step goes on, by strong induction on the
budget. A call's callee returns with `j` more steps left, so the caller goes
on with `j` more steps too; a tail call's callee's return is its caller's. The theorems with memory say the same of runs
with memory (`Koan.Execution.MemoryMonotone`). Congruence in the callee over
traced runs needs it: the source's callee may return at one budget and the
rest of the source's run end at another, and the whole ends at their sum.
-/

namespace Koan

open Memory

variable {B : Type} {σ : Type} {V : Type}

/-- A way of ending is _done_: a return or UB. Running out of fuel and being
stuck are not. -/
def TraceEnd.Done : TraceEnd B σ (Except Stuck (Result (V × Nat))) → Prop
  | .ok (.ok (.ret _), _, _) => True
  | .error _ => True
  | _ => False

/-- A way of ending with `j` more steps left on a return. -/
def TraceEnd.addLeft (j : Nat) :
    TraceEnd B σ (Except Stuck (Result (V × Nat))) → TraceEnd B σ (Except Stuck (Result (V × Nat)))
  | .ok (.ok (.ret (v, k)), t, s) => .ok (.ok (.ret (v, k + j)), t, s)
  | e => e

/-- A way of ending that is done is not stuck. -/
theorem TraceEnd.Done.notStuck : ∀ {e : TraceEnd B σ (Except Stuck (Result (V × Nat)))},
    e.Done → TraceEnd.NotStuck e
  | .ok (.ok (.ret _), _, _), _ => TraceEnd.notStuck_ok _ _ _
  | .error _, _ => TraceEnd.notStuck_error _ _

/-- A way of ending done after a trace is done before it. -/
theorem TraceEnd.Done.of_after {t : List B} :
    ∀ {e : TraceEnd B σ (Except Stuck (Result (V × Nat)))}, (e.after t).Done → e.Done
  | .ok (.ok (.ret _), _, _), _ | .error _, _ => trivial

/-- More steps left keep a way of ending done. -/
theorem TraceEnd.Done.addLeft (j : Nat) : ∀ {e : TraceEnd B σ (Except Stuck (Result (V × Nat)))},
    e.Done → (e.addLeft j).Done
  | .ok (.ok (.ret _), _, _), _ | .error _, _ => trivial

/-- No more steps left leave a way of ending as it is. -/
theorem TraceEnd.addLeft_zero :
    ∀ e : TraceEnd B σ (Except Stuck (Result (V × Nat))), e.addLeft 0 = e
  | .ok (.ok (.ret _), _, _) | .ok (.ok .fuelExhausted, _, _) | .ok (.error _, _, _)
  | .error _ => rfl

/-- Adding steps left commutes with a trace before. -/
theorem TraceEnd.addLeft_after (j : Nat) (t : List B) :
    ∀ e : TraceEnd B σ (Except Stuck (Result (V × Nat))),
      (e.after t).addLeft j = (e.addLeft j).after t
  | .ok (.ok (.ret _), _, _) | .ok (.ok .fuelExhausted, _, _) | .ok (.error _, _, _)
  | .error _ => rfl

variable {Mem : Type} {unit : Mem → Nat} [DecidableEq Mem]

/-- Adding steps left commutes with leaving a frame. -/
theorem TraceEnd.addLeft_exit (j : Nat) :
    ∀ e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (V × Nat))),
      TraceEnd.addLeft j (e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } :
          TraceState Mem unit))) =
        (e.addLeft j).map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.exit })
  | .ok (.ok (.ret _), _, _) | .ok (.ok .fuelExhausted, _, _) | .ok (.error _, _, _)
  | .error _ => rfl

/-- A way of ending done once a frame is left is done in the frame. -/
theorem TraceEnd.Done.of_exit :
    ∀ {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (V × Nat)))},
      TraceEnd.Done (V := V) (e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit } :
        TraceState Mem unit))) → e.Done
  | .ok (.ok (.ret _), _, _), _ | .error _, _ => trivial
  | .ok (.ok .fuelExhausted, _, _), h | .ok (.error _, _, _), h => h.elim

/-- Adding steps left commutes with a tail call's leaving a frame and
entering an empty one. -/
theorem TraceEnd.addLeft_exitEnter (j : Nat) :
    ∀ e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (V × Nat))),
      TraceEnd.addLeft j (e.map fun p => (p.1, p.2.1, ({ p.2.2 with mem := p.2.2.mem.exit.enter } :
          TraceState Mem unit))) =
        (e.addLeft j).map fun p => (p.1, p.2.1, { p.2.2 with mem := p.2.2.mem.exit.enter })
  | .ok (.ok (.ret _), _, _) | .ok (.ok .fuelExhausted, _, _) | .ok (.error _, _, _)
  | .error _ => rfl

/-- A way of ending done once a tail call's callee leaves its frame and
enters an empty one is done before. -/
theorem TraceEnd.Done.of_exitEnter :
    ∀ {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (V × Nat)))},
      TraceEnd.Done (V := V) (e.map fun p => (p.1, p.2.1, ({ p.2.2 with
        mem := p.2.2.mem.exit.enter } : TraceState Mem unit))) → e.Done
  | .ok (.ok (.ret _), _, _), _ | .error _, _ => trivial
  | .ok (.ok .fuelExhausted, _, _), h | .ok (.error _, _, _), h => h.elim

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
  [DialectDenote d (TraceM B (TraceState Mem unit))]
  [DialectExtCall d (TraceM B (TraceState Mem unit))] {M : Module d}

/-- Each return of a traced call, once its callee is entered, is a return
of the call with `j` more steps of fuel, leaving `j` more, and each UB is UB
there too, when the same holds of its callee's ops: what a call does at the
places of a signature takes no fuel. -/
theorem Func.traceCall_up_of {j n : Nat} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} {s : TraceState Mem unit}
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (hup : ∀ env (s₂ : TraceState Mem unit)
      (e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))),
      Func.traceOps B M n g env body s₂ e → e.Done →
        Func.traceOps B M (n + j) g env body s₂ (e.addLeft j))
    (h : Func.traceCall B M n g args body s e) (hd : e.Done) :
    Func.traceCall B M (n + j) g args body s (e.addLeft j) := by
  cases Func.traceCall_iff.1 h with
  | slotUB hs => exact Func.traceCall_iff.2 (.slotUB hs)
  | enterUB hs he => exact Func.traceCall_iff.2 (.enterUB hs he)
  | @body _ _ _ _ _ _ e hs he hr hne =>
    match e, hr, hne, hd with
    | .error _, hr, hne, _ => exact Func.traceCall_iff.2 (.body hs he (hup _ _ _ hr trivial) hne)
    | .ok (.ok (.ret p), t, s'), _, hne, _ => exact absurd rfl (hne p t s')
    | .ok (.ok .fuelExhausted, _, _), _, _, hd => exact hd.elim
    | .ok (.error _, _, _), _, _, hd => exact hd.elim
  | leaveUB hs he hr hc => exact Func.traceCall_iff.2 (.leaveUB hs he (hup _ _ _ hr trivial) hc)
  | ret hs he hr hc => exact Func.traceCall_iff.2 (.ret hs he (hup _ _ _ hr trivial) hc)

/-- Each return of a traced run of ops is a return of the run with `j` more
steps of fuel, from the same environment and traced state, that leaves `j`
more steps, after the same acts and in the same traced state; each UB is UB
of the run with more fuel, after the same acts. -/
theorem Func.traceOps_up (j n : Nat) :
    ∀ (f : Func d) (env : Env d) (os : List (Operation d)) (s : TraceState Mem unit) e,
      Func.traceOps B M n f env os s e → e.Done → Func.traceOps B M (n + j) f env os s (e.addLeft j) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env os s e he hd
    have hne := hd.notStuck
    match n, os, he with
    | 0, _, he =>
      cases Func.traceOps_zero.1 he
      exact hd.elim
    | _ + 1, [], he => exact absurd he (Func.traceOps_nil hne)
    | n + 1, o :: os, he =>
      have ihn := ih n (Nat.lt_succ_self n)
      rw [Nat.add_right_comm]
      have mk : ∀ {x}, TraceEnd.NotStuck x → Func.TStepPath M (n + j) f env o os s x →
          Func.traceOps B M (n + j + 1) f env (o :: os) s x :=
        fun hx h => (Func.tStepPath_iff hx).2 h
      have call : ∀ {n' : Nat} {g : Func d} {cargs : List (DVal d)} {body : List (Operation d)}
          {s₁ : TraceState Mem unit}
          {e₁ : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))},
          n' ≤ n → Func.traceCall B M n' g cargs body s₁ e₁ → e₁.Done →
          Func.traceCall B M (n' + j) g cargs body s₁ (e₁.addLeft j) :=
        fun hn' h₁ hd₁ => Func.traceCall_up_of
          (fun _ _ _ h hd => ih _ (Nat.lt_succ_of_le hn') _ _ _ _ _ h hd) h₁ hd₁
      have tail : ∀ {n' : Nat} {g : Func d} {genv : Env d} {body : List (Operation d)}
          {s₁ : TraceState Mem unit}
          {e₁ : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))},
          n' ≤ n → Func.traceTail B M n' g genv body s₁ e₁ → e₁.Done →
          Func.traceTail B M (n' + j) g genv body s₁ (e₁.addLeft j) := by
        intro n' g genv body s₁ e₁ hn' h₁ hd₁
        obtain ⟨e₂, h₂, rfl⟩ := (TraceM.run_inTail _ _ _).1 h₁
        rw [TraceEnd.addLeft_exitEnter]
        exact (TraceM.run_inTail _ _ _).2
          ⟨_, ih _ (Nat.lt_succ_of_le hn') _ _ _ _ _ h₂ hd₁.of_exitEnter, rfl⟩
      cases (Func.tStepPath_iff hne).1 he with
      | exitUB hreg hargs hT hos hx hc =>
        exact mk (TraceEnd.notStuck_error _ _) (.exitUB hreg hargs hT hos hx hc)
      | ret hreg hargs hT hos hx hs hc =>
        exact mk (TraceEnd.notStuck_ok _ _ _) (.ret hreg hargs hT hos hx hs hc)
      | goto hreg hargs hT hos hx hj h hc =>
        rw [TraceEnd.addLeft_after]
        have h₁ := ihn _ _ _ _ _ h hd.of_after
        exact mk ((hd.of_after.addLeft j).notStuck.after)
          (.goto hreg hargs hT hos hx hj h₁ hc)
      | tail hreg hargs hT hos ht hg hgr hen hx =>
        rw [TraceEnd.addLeft_after]
        exact mk ((hd.of_after.addLeft j).notStuck.after)
          (.tail hreg hargs hT hos (ht.up j) hg hgr hen (tail ht.le.1 hx hd.of_after))
      | tailPickUB hreg hargs hT hos hc hx =>
        exact mk (TraceEnd.notStuck_error _ _) (.tailPickUB hreg hargs hT hos hc hx)
      | tailPickExh _ _ _ _ _ _ _ => exact hd.elim
      | denoteUB hreg hargs hT hc hx =>
        exact mk (TraceEnd.notStuck_error _ _) (.denoteUB hreg hargs hT hc hx)
      | denote hreg hargs hT hc hx hlen h =>
        rw [TraceEnd.addLeft_after]
        have h₁ := ihn _ _ _ _ _ h hd.of_after
        exact mk ((hd.of_after.addLeft j).notStuck.after)
          (.denote hreg hargs hT hc hx hlen h₁)
      | callUB hreg hargs hT hc hg hen hx =>
        exact mk (TraceEnd.notStuck_error _ _)
          (.callUB hreg hargs hT (hc.up j) hg hen (call hc.le.1 hx trivial))
      | callExh _ _ _ _ _ _ _ => exact hd.elim
      | pickExh _ _ _ _ _ _ => exact hd.elim
      | callRet hreg hargs hT hc hg hen hx hty hlen h =>
        rw [TraceEnd.addLeft_after, TraceEnd.addLeft_after]
        have h₁ := ih _ (Nat.lt_succ_of_le (Nat.le_trans (Nat.min_le_right _ _) hc.le.1)) _ _ _ _ _
          h hd.of_after.of_after
        rw [← Nat.add_min_add_right] at h₁
        exact mk ((hd.of_after.of_after.addLeft j).notStuck.after.after)
          (.callRet hreg hargs hT (hc.up j) hg hen (call hc.le.1 hx trivial) hty hlen h₁)
      | extUB hreg hargs hT hc hg hdc hx =>
        exact mk (TraceEnd.notStuck_error _ _) (.extUB hreg hargs hT (hc.up j) hg hdc hx)
      | ext hreg hargs hT hc hg hdc hx hty hlen h =>
        rw [TraceEnd.addLeft_after, TraceEnd.addLeft_after]
        have h₁ := ih _ (Nat.lt_succ_of_le hc.le.1) _ _ _ _ _ h hd.of_after.of_after
        exact mk ((hd.of_after.of_after.addLeft j).notStuck.after.after)
          (.ext hreg hargs hT (hc.up j) hg hdc hx hty hlen h₁)
      | pickUB hreg hargs hT hc hx =>
        exact mk (TraceEnd.notStuck_error _ _) (.pickUB hreg hargs hT hc hx)

/-- Each return of a traced call, once its callee is entered, is a return
of the call with `j` more steps of fuel, leaving `j` more; each UB is UB
there too. -/
theorem Func.traceCall_up (j n : Nat) {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} {s : TraceState Mem unit}
    {e : TraceEnd B (TraceState Mem unit) (Except Stuck (Result (List (DVal d) × Nat)))}
    (h : Func.traceCall B M n g args body s e) (hd : e.Done) :
    Func.traceCall B M (n + j) g args body s (e.addLeft j) :=
  Func.traceCall_up_of (fun _ _ _ h hd => Func.traceOps_up j n _ _ _ _ _ h hd) h hd

end Koan
