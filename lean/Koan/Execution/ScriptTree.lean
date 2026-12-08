import Koan.Execution.TraceMemPaths
import Koan.Execution.Modes

/-!
# The tree of a scripted world

Each branch threads its own remaining answers and records the acts it has
shown. A program fault preserves their prefix. A script that cannot answer
the next event is an argument diagnostic. A computation relates to the
traced semantics when each program path has the same result and acts and
consumes exactly the matching prefix of the script.
-/

namespace Koan.Script

/-- The state of one execution path. `remaining` starts at the next scripted
answer. `revActs` holds the observations already made, newest first. -/
structure State (A σ W : Type) where
  state : σ
  remaining : List W
  revActs : List A := []

/-- Program UB is observable, while a world unable to answer an event is a
script diagnostic. Both preserve the trace already recorded on this path. -/
inductive Fault where
  | ub (reason : String)
  | misfit (reason : String)
  deriving Repr, DecidableEq

abbrev M (A σ W ε : Type) := ExceptT Fault (StateT (State A σ W) (ChoiceTree ε))

variable {A σ W ε α β : Type}

/-- The answers consumed by this sequence of acts leave exactly the given
suffix of the script. `fits` describes how one raw answer is read at the
actual event's types. -/
inductive Consumes (fits : W → A → Prop) : List W → List A → List W → Prop where
  | nil (rest : List W) : Consumes fits rest [] rest
  | cons {word act before after trace} (head : fits word act) (tail : Consumes fits before trace after) :
      Consumes fits (word :: before) (act :: trace) after

theorem Consumes.append {fits : W → A → Prop} {before mid after : List W} {t u : List A}
    (first : Consumes fits before t mid) (second : Consumes fits mid u after) :
    Consumes fits before (t ++ u) after := by
  induction first with
  | nil => exact second
  | cons head _ ih => exact .cons head (ih second)

/-- The trace accumulated since the input state and its matching prefix of
script entries. -/
structure Records (fits : W → A → Prop) (s : State A σ W) (tr : List A) (out : State A σ W) : Prop where
  revActs : out.revActs = tr.reverse ++ s.revActs
  consumed : Consumes fits s.remaining tr out.remaining

variable {fits : W → A → Prop}

/-- Attach the final memories to a returned value. Other ways of finishing
observe the already recorded acts. -/
def packResult (mem : σ) : Except Fault (Except Stuck (Result α)) → Except Fault (Except Stuck (Result (α × σ)))
  | .error e => .error e
  | .ok (.error e) => .ok (.error e)
  | .ok (.ok .fuelExhausted) => .ok (.ok .fuelExhausted)
  | .ok (.ok (.ret a)) => .ok (.ok (.ret (a, mem)))

/-- A computation in the scripted tree follows the traced semantics when each
of its values and each program UB has the recorded trace in the relation. -/
def Sound (fits : W → A → Prop) (x : M A σ W ε α) (y : TraceM A σ α) : Prop :=
  ∀ s result s', (x.run s).toSet (.ok (result, s')) → match result with
    | .ok a => ∃ tr, Records fits s tr s' ∧ y s.state (.ok (a, tr, s'.state))
    | .error (.ub r) => ∃ tr, Records fits s tr s' ∧ y s.state (.error (r, tr))
    | .error (.misfit _) => True

namespace Sound

theorem pureVal (a : α) : Sound (W := W) (ε := ε) (A := A) (σ := σ) fits (pure a) (pure a) := by
  intro s result s' h
  cases h
  exact ⟨[], ⟨rfl, .nil _⟩, rfl⟩

theorem bind {x : M A σ W ε α} {y : TraceM A σ α} (hx : Sound fits x y)
    {f : α → M A σ W ε β} {g : α → TraceM A σ β} (hs : ∀ a, Sound fits (f a) (g a)) :
    Sound fits (x >>= f) (y >>= g) := by
  intro s result s' h
  change ((x.run s).bind fun | (v, mid) => (ExceptT.bindCont f v) mid).toSet (.ok (result, s')) at h
  rw [ChoiceTree.toSet_bind] at h
  rcases h with ⟨⟨res, mid⟩, hleft, hright⟩ | ⟨_, _, he⟩
  · cases res with
    | error err =>
      cases hright
      cases err with
      | misfit why => trivial
      | ub r =>
        obtain ⟨tr, hrec, hrun⟩ := hx _ _ _ hleft
        exact ⟨tr, hrec, (TraceM.bind_apply ..).2 (.inr ⟨_, _, hrun, rfl⟩)⟩
    | ok a =>
      obtain ⟨tr, hrec, hrun⟩ := hx _ _ _ hleft
      have hk := hs a _ _ _ hright
      have combine {tr' : List A} (h : Records fits mid tr' s') : Records fits s (tr ++ tr') s' :=
        ⟨by simp [h.revActs, hrec.revActs, List.append_assoc], hrec.consumed.append h.consumed⟩
      cases result with
      | ok b =>
        obtain ⟨tr', hrec', hrun'⟩ := hk
        exact ⟨tr ++ tr', combine hrec', (TraceM.bind_apply ..).2
          (.inl ⟨_, _, _, _, hrun, hrun', rfl⟩)⟩
      | error err =>
        cases err with
        | misfit why => trivial
        | ub r =>
          obtain ⟨tr', hrec', hrun'⟩ := hk
          exact ⟨tr ++ tr', combine hrec', (TraceM.bind_apply ..).2
            (.inl ⟨_, _, _, _, hrun, hrun', rfl⟩)⟩
  · cases he

end Sound
end Koan.Script

namespace Koan.Script

open Memory

variable {A N W ε α : Type} {w : N → Nat} {fits : W → A → Prop}

/-- Lift an ordinary operation's choice tree. A fault carries its trace up
through the surrounding computation. An operation with no rule keeps the
operation diagnostic. -/
def memoryTree (s : State A (TraceState N w) W) : ChoiceTree ε (α × Memories N w) →
    ChoiceTree ε (Except Fault α × State A (TraceState N w) W)
  | .pure (a, mem) => .pure (.ok a, { s with state.mem := mem })
  | .ub r => .pure (.error (.ub r), s)
  | .noOutcome e => .noOutcome e
  | .choose width kind cont => .choose width kind fun b => memoryTree s (cont b)

/-- The stateful operation tree within a scripted execution. -/
def liftMem (x : StateT (Memories N w) (ChoiceTree ε) α) : M A (TraceState N w) W ε α :=
  ExceptT.mk fun s => memoryTree s (x s.state.mem)

/-- A tree that returns at once lifts to a scripted step that returns at
once. -/
theorem liftMem_pure (a : α) :
    liftMem (A := A) (W := W) (pure a : StateT (Memories N w) (ChoiceTree ε) α) = pure a := rfl

/-- Every path of the lifted tree either gives an ordinary memory result
or reports that operation's original UB. -/
theorem memoryTree_path (s : State A (TraceState N w) W) (t : ChoiceTree ε (α × Memories N w)) :
    ∀ result out, (memoryTree s t).toSet (.ok (result, out)) →
      (∃ a mem, t.toSet (.ok (a, mem)) ∧ result = .ok a ∧ out = { s with state.mem := mem }) ∨
        ∃ r, t.toSet (.ub r) ∧ result = .error (.ub r) ∧ out = s := by
  induction t with
  | pure p =>
    rcases p with ⟨a, mem⟩
    rintro _ _ h
    cases h
    exact .inl ⟨_, _, rfl, rfl, rfl⟩
  | ub r =>
    rintro _ _ h
    cases h
    exact .inr ⟨_, rfl, rfl, rfl⟩
  | noOutcome e => exact fun _ _ h => h.elim
  | choose width kind k ih =>
    rintro res out ⟨b, hb⟩
    rcases ih b res out hb with ⟨a, mem, ht, hres, hout⟩ | ⟨r, ht, hres, hout⟩
    · exact .inl ⟨a, mem, ⟨b, ht⟩, hres, hout⟩
    · exact .inr ⟨r, ⟨b, ht⟩, hres, hout⟩

/-- Running an ordinary operation in the scripted tree agrees with lifting
its memory semantics into the traced model. -/
theorem Sound.liftMem (x : StateT (Memories N w) (ChoiceTree ε) α) :
    Sound (A := A) (W := W) fits (liftMem x) (TraceM.liftMem fun mem => (x mem).toSet) := by
  intro s res out h
  rcases memoryTree_path s _ res out h with ⟨a, mem, hx, rfl, rfl⟩ | ⟨r, hx, rfl, rfl⟩
  · exact ⟨[], ⟨rfl, .nil _⟩, .inl ⟨_, _, hx, rfl⟩⟩
  · exact ⟨[], ⟨rfl, .nil _⟩, .inr ⟨_, hx, rfl⟩⟩

/-- Enter and leave the program frame while keeping the world's handles,
script position and observations. -/
instance scriptFrame [DecidableEq N] : MonadFrame (M A (TraceState N w) W ε) where
  frame x := ExceptT.mk fun s => (fun (r, t) => (r, { t with state.mem := t.state.mem.exit })) <$>
    x.run { s with state.mem := s.state.mem.enter }
  tail x := ExceptT.mk fun s =>
    (fun (r, t) => (r, { t with state.mem := t.state.mem.exit.enter })) <$>
      x.run { s with state.mem := s.state.mem.exit.enter }

/-- A function frame preserves the simulation. -/
theorem Sound.frame [DecidableEq N] {x : M A (TraceState N w) W ε α}
    {y : TraceM A (TraceState N w) α} (h : Sound fits x y) :
    Sound fits (MonadFrame.frame x) (MonadFrame.frame y) := by
  intro s res out hx
  change (ChoiceTree.bind (x.run _) _).toSet _ at hx
  rw [ChoiceTree.toSet_bind] at hx
  rcases hx with ⟨⟨r, t⟩, hx, he⟩ | ⟨_, _, he⟩
  · cases he
    have hy := h _ _ _ hx
    cases res with
    | ok a =>
      obtain ⟨tr, hrec, hrun⟩ := hy
      exact ⟨tr, ⟨hrec.revActs, hrec.consumed⟩, ⟨_, hrun, rfl⟩⟩
    | error err =>
      cases err with
      | misfit why => trivial
      | ub r =>
        obtain ⟨tr, hrec, hrun⟩ := hy
        exact ⟨tr, ⟨hrec.revActs, hrec.consumed⟩, ⟨_, hrun, rfl⟩⟩
  · cases he

/-- A tail call's frame, which takes its caller's place, preserves the
simulation. -/
theorem Sound.tail [DecidableEq N] {x : M A (TraceState N w) W ε α}
    {y : TraceM A (TraceState N w) α} (h : Sound fits x y) :
    Sound fits (MonadFrame.tail x) (MonadFrame.tail y) := by
  intro s res out hx
  change (ChoiceTree.bind (x.run _) _).toSet _ at hx
  rw [ChoiceTree.toSet_bind] at hx
  rcases hx with ⟨⟨r, t⟩, hx, he⟩ | ⟨_, _, he⟩
  · cases he
    have hy := h _ _ _ hx
    cases res with
    | ok a =>
      obtain ⟨tr, hrec, hrun⟩ := hy
      exact ⟨tr, ⟨hrec.revActs, hrec.consumed⟩, ⟨_, hrun, rfl⟩⟩
    | error err =>
      cases err with
      | misfit why => trivial
      | ub r =>
        obtain ⟨tr, hrec, hrun⟩ := hy
        exact ⟨tr, ⟨hrec.revActs, hrec.consumed⟩, ⟨_, hrun, rfl⟩⟩
  · cases he

end Koan.Script
