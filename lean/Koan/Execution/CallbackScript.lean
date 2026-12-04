import Koan.Execution.CallbackWorld
import Koan.Execution.CallbackSound

/-!
# A scripted response follows the world

The raw reader checks a response at the actual signature of the declaration
or callback. Successful and forbidden responses retain the same public
phase as the general world, including the actions supplied by the script.
-/

namespace Koan.CallbackWorld

variable {d : Dialect} [TyDenote d.Ty] {E A N W ε : Type} {w : N → Nat}

structure Reader (d : Dialect) [TyDenote d.Ty] (W : Type) where
  target : W → Option Name
  values : List d.Ty → W → Except String (Payload d)

def Choice.answerOf (surface : Surface d E A) : Choice d → A ⊕ Request d
  | .answer reply => .inl (surface.answer reply)
  | .callback req => .inr req

def Reader.decode (read : Reader d W) (mod : Module d) (results : List d.Ty) (word : W) :
    Except String (Choice d) :=
  match read.target word with
  | none => match read.values results word with
    | .error msg => .error msg
    | .ok payload => .ok (.answer payload)
  | some name => match mod.func? name with
    | none => .error s!"@{name} is not a function in this module"
    | some f => match read.values (f.params.map (·.2)) word with
      | .error msg => .error msg
      | .ok payload => .ok (.callback ⟨payload,name⟩)

/-- The raw word is evidence for the same typed arguments/results and
ordered actions as the act. The target's own definition supplies its types. -/
def Reader.Fits (read : Reader d W) (surface : Surface d E A) (word : W) (act : Phases d E A) : Prop :=
  ∃ (reply : Payload d), read.values (reply.values.map (·.1)) word = .ok reply ∧
    act.answer = match read.target word with
      | none => Sum.inl (surface.answer reply)
      | some name => Sum.inr ⟨reply, name⟩

variable [DecidableEq N] [DecidableEq d.Ty] [TyRefinement d.Ty] [TyPointers d.Ty] [DialectValidation d]

omit [DialectValidation d] in
theorem prepare_types {names : Nat → N} {s after : TraceState N w} {types : List d.Ty} {payload : Payload d}
    {cb : Bool} {values : List (DVal d)} (h : prepare names s types payload cb = some (values, after)) :
    payload.values.map (·.1) = types := by
  simp only [prepare, resolve, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, ok, _⟩ := h
  by_cases ht : payload.values.map (·.1) = types
  · exact ht
  · simp [guard, ht, failure] at ok

theorem decoded_fits {reader : Reader d W} {surface : Surface d E A} {access : Permissions d}
    {names : Nat → N} {mod : Module d} {name : Name} {params results : List d.Ty} {phase : CallBoundary d}
    {word : W} {choice : Choice d} {s : TraceState N w} {r : StepResult d E A N w}
    (hd : reader.decode mod results word = .ok choice)
    (hs : step surface access names mod name params results phase choice s = .ok r) :
    reader.Fits surface word r.act := by
  unfold Reader.decode at hd
  cases ht : reader.target word with
  | none =>
    simp [ht] at hd
    cases hv : reader.values results word with
    | error err => simp [hv] at hd
    | ok payload =>
      simp [hv] at hd
      subst choice
      simp only [step] at hs
      split at hs
      · rename_i vals he
        cases hs
        exact ⟨payload, prepare_types he ▸ hv, by simp [ht]⟩
      · cases hs
  | some target =>
    cases hg : mod.func? target with
    | none => simp [ht, hg] at hd
    | some f =>
      cases hv : reader.values (f.params.map (·.2)) word with
      | error err => simp [ht, hg, hv] at hd
      | ok payload =>
        simp [ht, hg, hv] at hd
        subst choice
        simp only [step, hg] at hs
        split at hs
        · rename_i vals he
          split at hs
          · split at hs <;> cases hs <;> exact ⟨payload, prepare_types he ▸ hv, by simp [ht]⟩
          · cases hs
        · cases hs

/-- Decode one raw response at its actual declaration or callback signature,
then apply its actions and typed transfer at the current state. -/
def Reader.word (reader : Reader d W) (surface : Surface d E A) (access : Permissions d) (names : Nat → N)
    (mod : Module d) (name : Name) (params results : List d.Ty) (phase : CallBoundary d) (word : W)
    (s : TraceState N w) : Except String (Except String (CallResponse d) × Phases d E A × TraceState N w) :=
  match reader.decode mod results word with
  | .error msg => .error (match reader.target word with
    | none => s!"in the answer for @{name}: {msg}"
    | some target => s!"in the callback to @{target} from @{name}: {msg}")
  | .ok choice => match step surface access names mod name params results phase choice s with
    | .error msg => .error msg
    | .ok r => .ok (r.transfer, r.act, r.state)

def scripted (reader : Reader d W) (surface : Surface d E A) (access : Permissions d) (names : Nat → N) :
    Respond d (Script.M (Phases d E A) (TraceState N w) W ε) := fun mod name params results phase =>
  ExceptT.mk fun cursor => .pure <|
    match cursor.remaining with
    | [] => (.error (.misfit s!"there is no answer for the call to @{name}"), cursor)
    | word :: words =>
      match reader.word surface access names mod name params results phase word cursor.state with
      | .error msg => (.error (.misfit msg), cursor)
      | .ok (next, act, after) => (next.mapError Script.Fault.ub, ⟨after, words, act :: cursor.revActs⟩)

theorem scripted_sound (reader : Reader d W) (surface : Surface d E A) (access : Permissions d) (names : Nat → N)
    (mod : Module d) (name : Name) (params results : List d.Ty) (phase : CallBoundary d) :
    Script.Sound (ε := ε) (σ := TraceState N w) (reader.Fits surface)
      (scripted reader surface access names mod name params results phase)
      (respond surface access names mod name params results phase) := by
  intro s result out path
  simp only [scripted, Reader.word, ExceptT.run_mk, ChoiceTree.toSet, Ev.ok.injEq] at path
  cases hw : s.remaining with
  | nil => simp only [hw] at path; cases path; trivial
  | cons word words =>
    simp only [hw] at path
    cases hd : reader.decode mod results word with
    | error msg => simp only [hd] at path; cases path; trivial
    | ok choice =>
      cases hs : step surface access names mod name params results phase choice s.state with
      | error msg => simp only [hd, hs] at path; cases path; trivial
      | ok r =>
        rcases r with ⟨how, act, after⟩
        have fits := decoded_fits hd hs
        cases how with
        | error why =>
          simp only [hd, hs, Except.mapError] at path
          cases path
          exact ⟨[act], ⟨rfl, hw ▸ .cons fits (.nil _)⟩, choice, _, hs, rfl⟩
        | ok how =>
          simp only [hd, hs, Except.mapError] at path
          cases path
          exact ⟨[act], ⟨rfl, hw ▸ .cons fits (.nil _)⟩, choice, _, hs, rfl⟩

end Koan.CallbackWorld
