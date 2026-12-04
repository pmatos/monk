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

def answerVolatile (read : ReadAnswer W) (ts : List Core.Ty) (inject : α → β)
    (access : σ → Core.VolatileStep σ α) (s : Script.State ScriptActs σ W) :
    Except Script.Fault β × Script.State ScriptActs σ W :=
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
          | some (v, next) => (.ok (inject v), ⟨next, words, Act.inl ⟨ev, (vs, actions)⟩ :: s.revActs⟩)
        else (.error (.misfit "the volatile reply has the wrong types"), s)

/-- Execute one selected access with the operand and result types at its
actual site in the sum. -/
def consumeVolatile (read : ReadAnswer W) (op : CoreGpu.Op) (h : opVolatile op = true)
    (args : HVector toType (sig op)) (s : Script.State ScriptActs (TraceState N (unitsOf lay)) W) :
    Except Script.Fault (HVector toType (returnTypes op)) × Script.State ScriptActs (TraceState N (unitsOf lay)) W :=
  match op with
  | .inr _ => nomatch h
  | .inl o => answerVolatile read (returnTypes (d := CoreDialect) o) HVector.toSum
      (o.volatileStep lay (fun n => names (.inl n)) h (HVector.ofSum args)) s

theorem answerVolatile_sound (read : ReadAnswer W) (ts : List Core.Ty) (inject : α → β)
    (access : σ → Core.VolatileStep σ α) :
    Script.Sound (ε := Core.Op) (AnswerFits read)
      (ExceptT.mk fun s => .pure (answerVolatile read ts inject access s))
      (TraceM.mapActs (fun a => [Act.inl a]) (inject <$> Core.VolatileStep.run access)) := by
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
            refine ⟨[Act.inl ⟨ev, (vs, acts)⟩], ⟨rfl, hremaining ▸ .cons ?_ (.nil _)⟩,
              (TraceM.inject_iff ..).2 ⟨.ok (v, [⟨ev, (vs, acts)⟩], next), ?_, rfl⟩⟩
            · simpa only [AnswerFits, Act.inl, htypes] using hread
            · simp only [Core.VolatileStep.run, he]
              exact ⟨_, v, next, hk, rfl⟩
        · cases h; trivial

/-- Each accepted scripted volatile access is an installed traced path,
including genuine UB before the script is read. -/
theorem consumeVolatile_sound (read : ReadAnswer W) (op : CoreGpu.Op) (h : opVolatile op = true)
    (args : HVector toType (sig op)) :
    letI := DialectTrace.traceAt (d := CoreGpu) lay names items
    Script.Sound (ε := Core.Op) (AnswerFits read)
      (ExceptT.mk fun s => .pure (consumeVolatile lay names read op h args s))
      (DialectDenote.denote op args) := by
  cases op with
  | inr => cases h
  | inl o =>
    dsimp only [DialectDenote.denote, DialectTrace.traceAt, coreGpu_instDialectTrace,
      Dialect.sum.instDialectTrace, Core.instDialectTrace]
    erw [Core.Op.volatileStep?_eq lay (fun n => names (.inl n)) o h]
    exact answerVolatile_sound read (returnTypes (d := CoreDialect) o)
      (HVector.toSum (base := CoreDialect) (e := GpuExt))
      (o.volatileStep lay (fun n => names (.inl n)) h (HVector.ofSum args))

end Koan.Gpu
