import Koan.Gpu.Trace
import Koan.Execution.ScriptTree

/-! A selected volatile operation checks its actual pointer and consumes the
next answer from the same world cursor as a declaration. Faults before a
request retain the prefix and leave the cursor in place. -/

namespace Koan.Gpu

variable [WorkItem] {W : Type} {N : Type} [DecidableEq N]
  (lay : N → MemLayout) (names : DialectEffects.Mem CoreGpu → N) (items : RunItems)

abbrev ScriptActs [WorkItem] := DialectTrace.Acts CoreGpu

abbrev Scripted {N W : Type} [WorkItem] (unit : N → Nat) := Script.M ScriptActs (TraceState N unit) W Core.Op

/-- The CLI supplies the reader for its script syntax. The model sees only
the decoded reply and ordered memory actions. -/
abbrev ReadAnswer (W : Type) := List Core.Ty → W → Except String (Core.Reply × List WorldAct)

/-- The CLI answer is consumed by this actual act exactly when reading it
at the world's reply types gives those values and the same actions. -/
def AnswerFits (read : ReadAnswer W) (word : W) (a : ScriptActs) : Prop :=
  match a.answer with
  | .inl (reply, actions) => read (reply.map (·.1)) word = .ok (reply, actions)
  | .inr _ => False

/-- The core act of one answered volatile access. -/
abbrev VolatileAct := Act Core.Event (Core.Reply × List WorldAct)

/-- Answer one checked access from the next word. A world records the
answered act in its own act type through `wrap`. -/
def answerVolatile {A : Type} (read : ReadAnswer W) (wrap : VolatileAct → A) (ts : List Core.Ty) (inject : α → β)
    (access : σ → Core.VolatileStep σ α) (s : Script.State A σ W) :
    Except Script.Fault β × Script.State A σ W :=
  match access s.state with
  | .fault r => (.error (.ub r), s)
  | .ask ev k =>
    match s.remaining with
    | [] => (.error (.misfit "there is no answer for the volatile access"), s)
    | word :: words =>
      match read ts word with
      | .error msg => (.error (.misfit s!"in the volatile answer: {msg}"), s)
      | .ok (vs, actions) =>
        if vs.map (·.1) = ts then
          match k (vs, actions) with
          | none => (.error (.misfit "the volatile access rejects this reply or its actions"), s)
          | some (v, next) => (.ok (inject v), ⟨next, words, wrap ⟨ev, (vs, actions)⟩ :: s.revActs⟩)
        else (.error (.misfit "the volatile reply has the wrong types"), s)

/-- Execute one selected access with the operand and result types at its
actual site in the sum, recording its act through `wrap`. -/
def consumeVolatileAs {A : Type} (read : ReadAnswer W) (wrap : VolatileAct → A) (op : CoreGpu.Op) (h : opVolatile op = true)
    (args : HVector toType (sig op)) (s : Script.State A (TraceState N (unitsOf lay)) W) :
    Except Script.Fault (HVector toType (returnTypes op)) × Script.State A (TraceState N (unitsOf lay)) W :=
  match op with
  | .inr _ => nomatch h
  | .inl o => answerVolatile read wrap (returnTypes (d := CoreDialect) o) HVector.toSum
      (o.volatileStep lay (fun n => names (.inl n)) h (HVector.ofSum args)) s

/-- Execute one selected access in a world whose acts are the sum's acts. -/
def consumeVolatile (read : ReadAnswer W) (op : CoreGpu.Op) (h : opVolatile op = true)
    (args : HVector toType (sig op)) (s : Script.State ScriptActs (TraceState N (unitsOf lay)) W) :
    Except Script.Fault (HVector toType (returnTypes op)) × Script.State ScriptActs (TraceState N (unitsOf lay)) W :=
  consumeVolatileAs lay names read Act.inl op h args s

omit [WorkItem] in
/-- An answer leaves the state unchanged, or consumes exactly one word and
records exactly one act. -/
theorem answerVolatile_step {A : Type} (read : ReadAnswer W) (wrap : VolatileAct → A) (ts : List Core.Ty)
    (inject : α → β) (access : σ → Core.VolatileStep σ α) (s : Script.State A σ W) :
    (answerVolatile read wrap ts inject access s).2 = s ∨ ∃ word a,
      s.remaining = word :: (answerVolatile read wrap ts inject access s).2.remaining ∧
      (answerVolatile read wrap ts inject access s).2.revActs = wrap a :: s.revActs := by
  unfold answerVolatile
  repeat' split
  all_goals first
    | exact .inl rfl
    | exact .inr ⟨_, _, by assumption, rfl⟩

omit [WorkItem] in
/-- A selected access never lengthens the script and records at most its own act. -/
theorem consumeVolatileAs_step {A : Type} (read : ReadAnswer W) (wrap : VolatileAct → A) (op : CoreGpu.Op)
    (h : opVolatile op = true) (args : HVector toType (sig op)) (s : Script.State A (TraceState N (unitsOf lay)) W) :
    (consumeVolatileAs lay names read wrap op h args s).2 = s ∨ ∃ word a,
      s.remaining = word :: (consumeVolatileAs lay names read wrap op h args s).2.remaining ∧
      (consumeVolatileAs lay names read wrap op h args s).2.revActs = wrap a :: s.revActs := by
  cases op with
  | inr => cases h
  | inl o => exact answerVolatile_step ..

omit [WorkItem] in
theorem consumeVolatileAs_keeps {A : Type} (read : ReadAnswer W) (wrap : VolatileAct → A) (op : CoreGpu.Op)
    (h : opVolatile op = true) (args : HVector toType (sig op)) (s : Script.State A (TraceState N (unitsOf lay)) W) :
    (consumeVolatileAs lay names read wrap op h args s).2.remaining.length ≤ s.remaining.length := by
  rcases consumeVolatileAs_step lay names read wrap op h args s with same | ⟨_, _, hw, _⟩
  · rw [same]; exact Nat.le_refl _
  · rw [hw]; simp

/-- A world's fit relation accepts each act that `read` produced from its word. -/
def ReadFits {A : Type} (read : ReadAnswer W) (wrap : VolatileAct → A) (fits : W → A → Prop) : Prop :=
  ∀ ts word vs actions ev, read ts word = .ok (vs, actions) → vs.map (·.1) = ts →
    fits word (wrap ⟨ev, (vs, actions)⟩)

omit [WorkItem] in
theorem answerVolatile_sound {A : Type} (read : ReadAnswer W) (wrap : VolatileAct → A) (fits : W → A → Prop)
    (hfit : ReadFits read wrap fits) (ts : List Core.Ty) (inject : α → β)
    (access : σ → Core.VolatileStep σ α) :
    Script.Sound (ε := Core.Op) fits
      (ExceptT.mk fun s => .pure (answerVolatile read wrap ts inject access s))
      (TraceM.mapActs (fun a => [wrap a]) (inject <$> Core.VolatileStep.run access)) := by
  intro s res out h
  simp only [ExceptT.run_mk, ChoiceTree.toSet, Ev.ok.injEq, answerVolatile] at h
  split at h
  · rename_i r hr
    cases h
    exact ⟨[], ⟨rfl, .nil _⟩, (TraceM.inject_iff ..).2
      ⟨.error (r, []), by simp [Core.VolatileStep.run, hr], rfl⟩⟩
  · rename_i ev k he
    split at h
    · cases h; trivial
    · rename_i word words hremaining
      split at h
      · cases h; trivial
      · rename_i vs acts hread
        split at h
        · rename_i htypes
          split at h
          · cases h; trivial
          · rename_i v next hk
            cases h
            refine ⟨[wrap ⟨ev, (vs, acts)⟩], ⟨rfl, hremaining ▸ .cons ?_ (.nil _)⟩,
              (TraceM.inject_iff ..).2 ⟨.ok (v, [⟨ev, (vs, acts)⟩], next), ?_, rfl⟩⟩
            · exact hfit _ _ _ _ _ hread htypes
            · simp only [Core.VolatileStep.run, he]
              exact ⟨_, v, next, hk, rfl⟩
        · cases h; trivial

/-- Each accepted scripted volatile access is an installed traced path,
including genuine UB before the script is read. A world that maps the sum's
acts with `g` records the image of the access's act through `wrap`. -/
theorem consumeVolatileAs_sound {A : Type} (read : ReadAnswer W) (wrap : VolatileAct → A)
    (g : ScriptActs → List A) (hg : ∀ a, g (Act.inl a) = [wrap a]) (fits : W → A → Prop)
    (hfit : ReadFits read wrap fits) (op : CoreGpu.Op) (h : opVolatile op = true)
    (args : HVector toType (sig op)) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay names items
    Script.Sound (ε := Core.Op) fits
      (ExceptT.mk fun s => .pure (consumeVolatileAs lay names read wrap op h args s))
      (TraceM.mapActs g (DialectDenote.denote op args)) := by
  cases op with
  | inr => cases h
  | inl o =>
    dsimp only [DialectDenote.denote, DialectTrace.traceAt, coreGpu_instDialectTrace,
      Dialect.sum.instDialectTrace, Core.instDialectTrace]
    erw [Core.Op.volatileStep?_eq lay (fun n => names (.inl n)) o h, TraceM.mapActs_mapActs]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hg]
    exact answerVolatile_sound read wrap fits hfit (returnTypes (d := CoreDialect) o)
      (HVector.toSum (base := CoreDialect) (e := GpuExt))
      (o.volatileStep lay (fun n => names (.inl n)) h (HVector.ofSum args))

/-- In the sum's own world a volatile act is checked by `AnswerFits`. -/
theorem answerFits_read (read : ReadAnswer W) : ReadFits read Act.inl (AnswerFits read) := by
  intro ts word vs actions ev hread htypes
  simpa only [AnswerFits, Act.inl, htypes] using hread

theorem consumeVolatile_sound (read : ReadAnswer W) (op : CoreGpu.Op) (h : opVolatile op = true)
    (args : HVector toType (sig op)) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay names items
    Script.Sound (ε := Core.Op) (AnswerFits read)
      (ExceptT.mk fun s => .pure (consumeVolatile lay names read op h args s))
      (DialectDenote.denote op args) := by
  have sound := consumeVolatileAs_sound lay names items read Act.inl (fun a => [a]) (fun _ => rfl)
    (AnswerFits read) (answerFits_read read) op h args
  rwa [TraceM.mapActs_singleton] at sound

end Koan.Gpu
