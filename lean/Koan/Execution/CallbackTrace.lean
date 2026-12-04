import Koan.Execution.Trace

namespace Koan.CallbackTrace

/-! A callback result is a response phase of its suspended invocation. Only
`E` is a public program event. `R` is a request from the world, `T` the
observation of returning from that callback, and `A` a final world answer. -/

variable {E A R T : Type}

abbrev Phase (E A R T : Type) := Act (E ⊕ T) (A ⊕ R)

mutual
  inductive Observation (E A R T : Type) where
    | event (e : E) (exchange : Exchange E A R T)
  inductive Exchange (E A R T : Type) where
    | done (answer : A)
    | callback (request : R) (nested : List (Observation E A R T))
        (returned : Option (T × Exchange E A R T))
end

mutual
  def Observation.phases : Observation E A R T → List (Phase E A R T)
    | .event e x => x.phases (.inl e)
  termination_by o => sizeOf o
  decreasing_by simp_wf

  def Exchange.phases : Exchange E A R T → E ⊕ T → List (Phase E A R T)
    | .done a, event => [⟨event, .inl a⟩]
    | .callback req nested ret, event =>
      ⟨event, .inr req⟩ :: (nested.attach.flatMap fun p => p.1.phases) ++
        match ret with
        | none => []
        | some (t, tail) => tail.phases (.inr t)
  termination_by x _ => sizeOf x
  decreasing_by
    all_goals simp_wf
    all_goals first | omega | have h := List.sizeOf_lt_of_mem p.property; omega
end

theorem callback_phases (e : E ⊕ T) (req : R) (nested : List (Observation E A R T))
    (ret : Option (T × Exchange E A R T)) :
    (Exchange.callback req nested ret).phases e =
      ⟨e, .inr req⟩ :: (nested.flatMap Observation.phases) ++
        match ret with | none => [] | some (t, tail) => tail.phases (.inr t) := by
  rw [Exchange.phases.eq_def]
  simp

structure Finished (E A R T : Type) where
  request : R
  nested : List (Observation E A R T)
  returned : T

def Finished.wrap (p : Finished E A R T) (tail : Exchange E A R T) : Exchange E A R T :=
  .callback p.request p.nested (some (p.returned, tail))

theorem Finished.wrap_suffix (prior : List (Finished E A R T)) (x y : Exchange E A R T)
    (tail : List (Phase E A R T)) (h : ∀ e, y.phases e = x.phases e ++ tail) :
    ∀ e, (prior.foldl (fun t p => p.wrap t) y).phases e =
      (prior.foldl (fun t p => p.wrap t) x).phases e ++ tail := by
  induction prior generalizing x y with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    intro e
    simp [Finished.wrap, callback_phases, h, List.append_assoc]

structure Frame (E A R T : Type) where
  event : E
  finishedRev : List (Finished E A R T)
  request : R
  nestedRev : List (Observation E A R T)

structure Cursor (E A R T : Type) where
  rootsRev : List (Observation E A R T) := []
  frames : List (Frame E A R T) := []

def Frame.act (f : Frame E A R T) (next : Option (T × Exchange E A R T)) : Observation E A R T :=
  let current := Exchange.callback f.request f.nestedRev.reverse next
  .event f.event (f.finishedRev.foldl (fun tail past => past.wrap tail) current)

def Frame.push (f : Frame E A R T) (a : Observation E A R T) := {f with nestedRev := a :: f.nestedRev}

def Frame.more (f : Frame E A R T) (ret : T) (req : R) : Frame E A R T :=
  ⟨f.event, ⟨f.request, f.nestedRev.reverse, ret⟩ :: f.finishedRev, req, []⟩

theorem Frame.appendAct (f : Frame E A R T) (a : Observation E A R T) :
    ((f.push a).act none).phases = (f.act none).phases ++ a.phases := by
  simp only [Observation.phases.eq_def, Frame.act, Frame.push]
  apply Finished.wrap_suffix
  intro e
  simp [callback_phases, List.flatMap_append]
  exact Observation.phases.eq_def a

theorem Frame.answerAct (f : Frame E A R T) (ret : T) (a : A) :
    (f.act (some (ret, .done a))).phases = (f.act none).phases ++ [⟨.inr ret, .inl a⟩] := by
  simp only [Observation.phases.eq_def, Frame.act]
  apply Finished.wrap_suffix
  intro e
  simp [Exchange.phases.eq_def]

theorem Frame.moreAct (f : Frame E A R T) (ret : T) (req : R) :
    ((f.more ret req).act none).phases = (f.act none).phases ++ [⟨.inr ret, .inr req⟩] := by
  simp only [Frame.act, Frame.more, Observation.phases.eq_def, List.foldl_cons]
  apply Finished.wrap_suffix
  intro e
  simp [Finished.wrap, callback_phases]

def Cursor.add (c : Cursor E A R T) (a : Observation E A R T) : Cursor E A R T :=
  match c.frames with
  | [] => { c with rootsRev := a :: c.rootsRev }
  | f :: stack => { c with frames := f.push a :: stack }

def Cursor.step (c : Cursor E A R T) (phase : Phase E A R T) : Option (Cursor E A R T) :=
  match phase.event, phase.answer with
  | .inl e, .inl a => some (c.add (.event e (.done a)))
  | .inl e, .inr req => some { c with frames := ⟨e, [], req, []⟩ :: c.frames }
  | .inr ret, answer =>
    match c.frames with
    | [] => none
    | f :: stack =>
      match answer with
      | .inl a => some (({c with frames := stack} : Cursor E A R T).add (f.act (some (ret, .done a))))
      | .inr req =>
        some {c with frames := f.more ret req :: stack}

def Cursor.observe (c : Cursor E A R T) : List (Observation E A R T) :=
  pack c.frames none
where
  pack : List (Frame E A R T) → Option (Observation E A R T) → List (Observation E A R T)
    | [], some innermost => (innermost :: c.rootsRev).reverse
    | [], none => c.rootsRev.reverse
    | f :: stack, inner =>
      let rev := match inner with
        | none => f.nestedRev
        | some a => a :: f.nestedRev
      pack stack (some (({f with nestedRev := rev} : Frame E A R T).act none))

def project (phases : List (Phase E A R T)) : Option (List (Observation E A R T)) :=
  Cursor.observe <$> phases.foldlM Cursor.step {}

def Cursor.phases (c : Cursor E A R T) : List (Phase E A R T) :=
  c.rootsRev.reverse.flatMap Observation.phases ++
    c.frames.reverse.flatMap fun f => (f.act none).phases

theorem Cursor.add_phases (c : Cursor E A R T) (a : Observation E A R T) :
    (c.add a).phases = c.phases ++ a.phases := by
  rcases c with ⟨roots, frames⟩
  cases frames with
  | nil => simp [add, phases]
  | cons f stack => simp [add, phases, Frame.appendAct, List.append_assoc]

theorem fresh_phases (e : E) (r : R) :
    ((⟨e, [], r, []⟩ : Frame E A R T).act none).phases = [⟨.inl e, .inr r⟩] := by
  rw [Observation.phases.eq_def]
  simp [Frame.act, Exchange.phases.eq_def]

theorem Cursor.step_phases (c c' : Cursor E A R T) (p : Phase E A R T) (step : c.step p = some c') :
    c'.phases = c.phases ++ [p] := by
  rcases p with ⟨(e | t), (a | r)⟩
  · cases step
    rw [add_phases]
    simp [Observation.phases.eq_def, Exchange.phases.eq_def]
  · cases step
    simp [phases, fresh_phases, List.append_assoc]
  · rcases c with ⟨roots, (_ | ⟨f, stack⟩)⟩
    · cases step
    · cases step
      rw [add_phases, Frame.answerAct]
      simp [phases, List.append_assoc]
  · rcases c with ⟨roots, (_ | ⟨f, stack⟩)⟩
    · cases step
    · cases step
      simp [phases, Frame.moreAct, List.append_assoc]

theorem Cursor.observe_phases (c : Cursor E A R T) : c.observe.flatMap Observation.phases = c.phases := by
  have h (frames : List (Frame E A R T)) (inner : Option (Observation E A R T)) :
      (observe.pack c frames inner).flatMap Observation.phases =
        c.rootsRev.reverse.flatMap Observation.phases ++
        frames.reverse.flatMap (fun f => (f.act none).phases) ++ (inner.map Observation.phases).getD [] := by
    induction frames generalizing inner with
    | nil => cases inner <;> simp [observe.pack]
    | cons f frames ih =>
      cases inner with
      | none => rw [observe.pack, ih]; simp [List.append_assoc]
      | some a =>
        rw [observe.pack, ih]
        change _ ++ _ ++ (some ((f.push a).act none).phases).getD [] = _
        simp [Frame.appendAct, List.append_assoc]
  simpa [observe, phases] using h c.frames none

/-- Expanding the public projection recovers every exchange in order, even
when the last request has not returned or a nested callback is suspended. -/
theorem project_phases (input : List (Phase E A R T)) (result : List (Observation E A R T))
    (ok : project input = some result) : result.flatMap Observation.phases = input := by
  have walk (c : Cursor E A R T) (xs : List (Phase E A R T)) (c' : Cursor E A R T)
      (h : xs.foldlM Cursor.step c = some c') : c'.phases = c.phases ++ xs := by
    induction xs generalizing c with
    | nil => cases h; simp
    | cons x xs ih =>
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨mid, hs, ht⟩ := h
      rw [ih mid ht, c.step_phases mid x hs]
      simp
  unfold project at ok
  cases h : input.foldlM Cursor.step ({} : Cursor E A R T) with
  | none => simp [h] at ok
  | some c =>
    simp [h] at ok
    rw [← ok, Cursor.observe_phases, walk {} input c h]
    rfl

end Koan.CallbackTrace
