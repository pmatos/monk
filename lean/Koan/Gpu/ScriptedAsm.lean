import Koan.Core.AsmScriptResults
import Koan.Gpu.Asm

/-!
# Assembly instructions in the core and GPU machine

The actual instruction determines the typed responder. A GPU extension
instruction and all other core instructions continue through their own
handlers. The event injection and oracle belong to the surrounding world,
so different instructions share its ordered cursor and keyed answers.
-/

namespace Koan.Gpu

variable {N A W : Type} [DecidableEq N] {w : N → Nat}

/-- Execute the selected assembly site inside the world's current state.
The result vector is returned in the sum's types for the machine's frame. -/
def consumeAssembly (μ : Nat → N) (inject : Act Core.AsmRequest Core.AsmTraceAnswer → A)
    (read : List Core.Ty → W → Except String Core.AsmTraceAnswer) (oracle : Core.AsmOracle N)
    (op : CoreGpu.Op) (selected : opAssembly op = true) (args : HVector toType (sig op))
    (s : Script.State A (TraceState N w) W) :
    Except Script.Fault (HVector toType (returnTypes op)) × Script.State A (TraceState N w) W :=
  match (assembly? op).get selected with
  | .block b ts rs =>
    let step := Core.consumeTypedAsm μ inject read oracle b ts rs
      (HVector.ofSum (base := CoreDialect) (e := GpuExt) args) s
    (step.1.map HVector.toSum, step.2)

theorem consumeAssembly_cursor (μ : Nat → N) (inject : Act Core.AsmRequest Core.AsmTraceAnswer → A)
    (read : List Core.Ty → W → Except String Core.AsmTraceAnswer) (oracle : Core.AsmOracle N)
    (op : CoreGpu.Op) (selected : opAssembly op = true) (args : HVector toType (sig op))
    (s : Script.State A (TraceState N w) W) :
    Core.AsmCursorStep inject s (consumeAssembly μ inject read oracle op selected args s).2 := by
  cases op with
  | inl op =>
    cases op <;> first
      | exact Core.consumeTypedAsm_cursor μ inject read oracle _ _ _ _ s
      | cases selected
  | inr op => cases selected

/-- The selected instruction in the relational semantics of a mixed-dialect
module. Re-indexing its results leaves the world response and memory intact. -/
def tracedAssembly (μ : Nat → N) (inject : Act Core.AsmRequest Core.AsmTraceAnswer → A)
    (oracle : Core.AsmOracle N) (op : CoreGpu.Op) (selected : opAssembly op = true)
    (args : HVector toType (sig op)) : TraceM A (TraceState N w) (HVector toType (returnTypes op)) :=
  match (assembly? op).get selected with
  | .block b ts rs => HVector.toSum <$> TraceM.mapActs (fun a => [inject a])
      (Core.typedAsm μ oracle b ts rs (HVector.ofSum (base := CoreDialect) (e := GpuExt) args))

/-- Moving a deterministic responder's result to the enclosing dialect
preserves the same observable acts and script consumption on every path. -/
theorem mapResponse_sound {ε σ α β : Type} (fits : W → A → Prop) (f : α → β)
    (step : Script.State A σ W → Except Script.Fault α × Script.State A σ W)
    (rel : TraceM A σ α)
    (sound : Script.Sound (ε := ε) fits (ExceptT.mk fun s => .pure (step s)) rel) :
    Script.Sound (ε := ε) fits (ExceptT.mk fun s => .pure ((step s).1.map f, (step s).2)) (f <$> rel) := by
  intro s result out path
  cases hstep : step s with
  | mk res after =>
    simp only [ExceptT.run_mk, ChoiceTree.toSet, hstep, Ev.ok.injEq, Prod.mk.injEq] at path
    obtain ⟨rfl, rfl⟩ := path
    have sim := sound s res out (by simp [ExceptT.run_mk, ChoiceTree.toSet, hstep])
    cases res with
    | ok value =>
      obtain ⟨tr, records, admits⟩ := sim
      exact ⟨tr, records, .ok (value, tr, out.state), admits, .ok (f value, [], out.state),
        rfl, by simp [TraceEnd.after]⟩
    | error err =>
      cases err with
      | misfit msg => trivial
      | ub reason =>
        obtain ⟨tr, records, admits⟩ := sim
        exact ⟨tr, records, .error (reason, tr), admits, rfl⟩

/-- At the operation selected by the real machine, every scripted return or
program fault is a path of the mixed-dialect relation with the same trace. -/
theorem consumeAssembly_sound {ε} (μ : Nat → N) (inject : Act Core.AsmRequest Core.AsmTraceAnswer → A)
    (read : List Core.Ty → W → Except String Core.AsmTraceAnswer) (oracle : Core.AsmOracle N)
    (fits : W → A → Prop) (op : CoreGpu.Op) (selected : opAssembly op = true)
    (args : HVector toType (sig op))
    (readsAct : ∀ word (event : Core.AsmRequest) answer, read event.results word = .ok answer → fits word (inject ⟨event, answer⟩)) :
    Script.Sound (ε := ε) fits
      (ExceptT.mk fun s => .pure (consumeAssembly (w := w) μ inject read oracle op selected args s))
      (tracedAssembly μ inject oracle op selected args) := by
  cases op with
  | inl op =>
    cases op <;> try contradiction
    case asmBlock b ts rs =>
      let baseArgs := HVector.ofSum (base := CoreDialect) (e := GpuExt) args
      exact mapResponse_sound (ε := ε) (σ := TraceState N w) (α := HVector toType rs) fits (HVector.toSum (base := CoreDialect) (e := GpuExt))
        (Core.consumeTypedAsm (w := w) μ inject read oracle b ts rs baseArgs)
        (TraceM.mapActs (fun a => [inject a]) (Core.typedAsm μ oracle b ts rs baseArgs))
        (Core.consumeTypedAsm_sound (ε := ε) (w := w) μ inject read oracle fits b ts rs baseArgs readsAct)
  | inr op => cases selected

end Koan.Gpu
