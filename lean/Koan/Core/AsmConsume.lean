import Koan.Core.AsmScript
import Koan.Execution.ScriptTree

/-!
# Assembly and the single scripted cursor

Observable and unobservable assembly resume the same typed operation. An
observable response consumes exactly the next answer and records its act.
Unobservable assembly consults only the keyed table and preserves the
ordered cursor and trace. An invalid response reports a script error.
-/

namespace Koan.Core

variable {N W A : Type} [DecidableEq N] {w : N → Nat}

def finishScriptAsm (s : Script.State A (TraceState N w) W) :
    AsmResult N w → Except Script.Fault (List (DVal CoreDialect)) × Script.State A (TraceState N w) W
  | .error r => (.error (.ub r), s)
  | .ok (vs, after) => (.ok vs, {s with state := after})

/-- Choose and validate the response to an actual assembly instruction.
The surrounding dialect supplies the injection into its public acts, and
its existing ordered parser reads the answer at the declared types. -/
def consumeAsm (μ : Nat → N) (inject : Act AsmRequest AsmTraceAnswer → A)
    (read : List Ty → W → Except String AsmTraceAnswer) (oracle : AsmOracle N)
    (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (s : Script.State A (TraceState N w) W) :
    Except Script.Fault (List (DVal CoreDialect)) × Script.State A (TraceState N w) W :=
  match asmStep μ b rs args s.state with
  | .ordered event resume => match s.remaining with
    | [] => (.error (.misfit "no ordered answer for observable assembly"), s)
    | word :: words => match read rs word with
      | .error why => (.error (.misfit why), s)
      | .ok answer => match resume answer with
        | none => (.error (.misfit "assembly answer violates its types, permissions or memory bounds"), s)
        | some result => finishScriptAsm
            {s with remaining := words, revActs := inject ⟨event, answer⟩ :: s.revActs} result
  | .keyed key resume => match oracle.answer key with
    | none => (.error (.misfit "no keyed answer for unobservable assembly"), s)
    | some answer => match resume answer with
      | none => (.error (.misfit "keyed assembly answer violates its types, permissions or memory bounds"), s)
      | some result => finishScriptAsm s result

/-- The cursor of a handled assembly site either stays in place or consumes
exactly one ordered answer and records exactly its assembly act. This also
covers program faults and malformed input. -/
def AsmCursorStep {σ : Type} (inject : Act AsmRequest AsmTraceAnswer → A)
    (start next : Script.State A σ W) : Prop :=
  (next.remaining = start.remaining ∧ next.revActs = start.revActs) ∨
    ∃ word act, start.remaining = word :: next.remaining ∧ next.revActs = inject act :: start.revActs

theorem AsmCursorStep.remaining_le {σ : Type} {inject : Act AsmRequest AsmTraceAnswer → A}
    {start next : Script.State A σ W} (h : AsmCursorStep inject start next) :
    next.remaining.length ≤ start.remaining.length := by
  rcases h with ⟨eq, _⟩ | ⟨_, _, eq, _⟩ <;> simp [eq]

theorem AsmCursorStep.preserves {σ : Type} {inject : Act AsmRequest AsmTraceAnswer → A}
    {start next : Script.State A σ W} (h : AsmCursorStep inject start next)
    (holds : List A → Prop) (ordinary : ∀ a tr, holds tr → holds (inject a :: tr))
    (before : holds start.revActs) : holds next.revActs := by
  rcases h with ⟨_, log⟩ | ⟨_, act, _, log⟩
  · exact log ▸ before
  · rw [log]
    exact ordinary _ _ before

theorem consumeAsm_cursor (μ : Nat → N) (inject : Act AsmRequest AsmTraceAnswer → A)
    (read : List Ty → W → Except String AsmTraceAnswer) (oracle : AsmOracle N)
    (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect)) (s : Script.State A (TraceState N w) W) :
    AsmCursorStep inject s (consumeAsm μ inject read oracle b rs args s).2 := by
  unfold consumeAsm
  split
  · split
    · exact .inl ⟨rfl, rfl⟩
    · rename_i word words remaining
      split
      · exact .inl ⟨rfl, rfl⟩
      · split
        · exact .inl ⟨rfl, rfl⟩
        · rename_i result _
          cases result <;> exact .inr ⟨word, _, remaining, rfl⟩
  · split
    · exact .inl ⟨rfl, rfl⟩
    · split
      · exact .inl ⟨rfl, rfl⟩
      · rename_i result _
        cases result <;> exact .inl ⟨rfl, rfl⟩

/-- A successful response or permitted program UB follows the relational
assembly rule at the same fixed oracle. The surrounding dialect identifies
which typed public act an ordered script word supplies. Key lookups never
consume a word of that stream. -/
theorem consumeAsm_sound {ε : Type} (μ : Nat → N) (inject : Act AsmRequest AsmTraceAnswer → A)
    (read : List Ty → W → Except String AsmTraceAnswer) (oracle : AsmOracle N)
    (fits : W → A → Prop) (b : AsmBlock) (rs : List Ty) (args : List (DVal CoreDialect))
    (readsAct : ∀ word (event : AsmRequest) answer, read event.results word = .ok answer → fits word (inject ⟨event, answer⟩)) :
    Script.Sound (ε := ε) (σ := TraceState N w) fits
      (ExceptT.mk fun s => .pure (consumeAsm μ inject read oracle b rs args s))
      (TraceM.mapActs (fun a => [inject a]) (traceAsm μ oracle b rs args)) := by
  intro s result out path
  simp only [ExceptT.run_mk, ChoiceTree.toSet, Ev.ok.injEq, consumeAsm] at path
  have rule := asmStep_admits μ oracle b rs args s.state
  split at path
  · rename_i event resume suspended
    split at path
    · cases path; trivial
    · rename_i word words remaining
      split at path
      · cases path; trivial
      · rename_i answer parsed
        split at path
        · cases path; trivial
        · rename_i finish resumed
          have admitted := (rule (asmEnd [⟨event, answer⟩] finish)).mp (by
            rw [suspended]; exact ⟨answer, finish, resumed, rfl⟩)
          have signature : event.results = rs := by
            unfold asmStep at suspended
            split at suspended <;> cases suspended
            rfl
          have consumed := remaining ▸ Script.Consumes.cons
            (readsAct word event answer (signature ▸ parsed)) (Script.Consumes.nil words)
          cases finish with
          | error r =>
            cases path
            exact ⟨_, ⟨rfl, consumed⟩, _, admitted, rfl⟩
          | ok pair =>
            obtain ⟨vs, next⟩ := pair
            cases path
            exact ⟨_, ⟨rfl, consumed⟩, _, admitted, rfl⟩
  · rename_i key resume suspended
    split at path
    · cases path; trivial
    · rename_i answer found
      split at path
      · cases path; trivial
      · rename_i finish resumed
        have admitted := (rule (asmEnd [] finish)).mp (by
          rw [suspended]; exact ⟨answer, finish, found, resumed, rfl⟩)
        cases finish with
        | error r =>
          cases path
          exact ⟨[], ⟨rfl, .nil _⟩, _, admitted, rfl⟩
        | ok pair =>
          obtain ⟨vs, next⟩ := pair
          cases path
          exact ⟨[], ⟨rfl, .nil _⟩, _, admitted, rfl⟩

end Koan.Core
