import Koan.Execution.Morphism
import Koan.Execution.SummarySound

/-! Mapping runs for the operations their entry can actually reach. A module
may have other definitions whose instructions need a different interpreter. -/

namespace Koan

/-- The identity comparison for two interpretations in the same monad. -/
def MonadMorphism.identity (m : Type → Type) [Monad m] : MonadMorphism m m :=
  ⟨id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩


variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    (φ : MonadMorphism m n) [MonadFrame m] [MonadFrame n]
    {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d]
    [DialectDenote d m] [DialectDenote d n] [DialectExtCall d m] [DialectExtCall d n]

/-- Every reachable occurrence has its mapped meaning. A resolved call
remains inside the same set of functions, including a dynamically picked call. -/
structure MonadMorphism.MapsReachable (M : Module d) (active : Func d → Prop) : Prop where
  denote : ∀ {f}, active f → ∀ {o : Operation d}, o ∈ f.allOps → ∀ args,
    φ.map (DialectDenote.denote (m := m) o.op args) = DialectDenote.denote (m := n) o.op args
  exit : ∀ {f}, active f → ∀ {o : Operation d}, o ∈ f.allOps → ∀ args,
    φ.map (DialectDenote.exit (m := m) o.op args) = DialectDenote.exit (m := n) o.op args
  pick : ∀ {f}, active f → ∀ {o : Operation d}, o ∈ f.allOps → ∀ good args,
    φ.map (DialectDenote.pick (m := m) o.op good args) = DialectDenote.pick (m := n) o.op good args
  callee : ∀ {f}, active f → ∀ {o : Operation d}, o ∈ f.allOps → ∀ {g name},
    M.func? name = some g → isTerminator o.op = false →
    (callee? o.op = some (.fixed name) ∨ callee? o.op = some .picked) → active g

omit [MonadFrame m] [MonadFrame n] in
/-- Only the successful case of a machine check can run its continuation. -/
theorem MonadMorphism.afterCheck {ε α β : Type} (check : Except ε α)
    (x : α → ExceptT ε m β) (y : α → ExceptT ε n β)
    (mapped : ∀ a, check = .ok a → (φ.except ε).map (x a) = y a) :
    (φ.except ε).map (liftExcept check >>= x) = (liftExcept check >>= y) := by
  cases check with
  | ok a => simpa [liftExcept] using mapped a rfl
  | error e =>
    simp only [liftExcept, ExceptT.bind_throw]
    exact φ.except_liftExcept (ε := ε) (α := β) (.error e)

theorem Func.runOps_map_reachable {M : Module d} {active : Func d → Prop}
    (h : φ.MapsReachable M active) (hx : φ.MapsExtCall (d := d)) (frame : φ.MapsFrame)
    (fuel : Nat) : ∀ (f : Func d), active f → ∀ env os, (∀ o ∈ os, o ∈ f.allOps) →
      (φ.except Stuck).map (Func.runOps (m := m) M fuel f env os) =
        Func.runOps (m := n) M fuel f env os := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro f member env os ops
    match fuel, os with
    | 0, _ => simp [Func.runOps, (φ.except Stuck).map_pure]
    | _ + 1, [] => simp [Func.runOps, φ.except_liftExcept]
    | k + 1, o :: os =>
      have here := ops o List.mem_cons_self
      have tail : ∀ a ∈ os, a ∈ f.allOps := fun a ha => ops a (List.mem_cons_of_mem _ ha)
      have nested {g : Func d} {vs : List (DVal d)} {body genv} (hen : g.enter vs = .ok (body, genv)) :
          ∀ a ∈ body, a ∈ g.allOps := by
        intro a ha
        obtain ⟨b, hb, ho⟩ := (Func.enter_ops hen).1 a ha
        exact Func.mem_allOps hb ho
      have jump {b : Block d} {env' succs ix} (hj : f.jump env succs ix = .ok (b, env')) :
          ∀ a ∈ b.body, a ∈ f.allOps := by
        obtain ⟨s, _, _, hb, _⟩ := Func.jump_eq_ok hj
        exact fun _ ha => Func.mem_allOps (Func.block?_some hb).1 ha
      have afterTail (n' : Nat) (lt : n' < k + 1) (env') := ih n' lt f member env' os tail
      have jumpRun {succs ix} {dest : Block d × Env d}
          (hj : f.jump env succs ix = .ok dest) :
          (φ.except Stuck).map (Func.runOps (m := m) M k f dest.2 dest.1.body) =
            Func.runOps (m := n) M k f dest.2 dest.1.body :=
        ih k (by omega) f member _ _ (jump hj)
      have callRun (k' : Nat) (lt : k' < k + 1) {g name} (lookup : M.func? name = some g)
          (nt : ¬isTerminator o.op = true)
          (call : callee? o.op = some (.fixed name) ∨ callee? o.op = some .picked)
          {args : List (DVal d)} {dest : List (Operation d) × Env d}
          (enter : g.enter args = .ok dest) :
          (φ.except Stuck).map (Func.runOps (m := m) M k' g dest.2 dest.1) =
            Func.runOps (m := n) M k' g dest.2 dest.1 :=
        ih k' lt g (h.callee member here lookup (Bool.eq_false_iff.mpr nt) call) _ _ (nested enter)
      have hx' : ∀ (g : Name) (args : List (DVal d)) (rs : List d.Ty),
          φ.map (DialectExtCall.extCall (m := m) g args rs) =
            DialectExtCall.extCall (m := n) g args rs := hx
      simp only [Func.runOps]
      all_goals repeat' first
        | (rw [jumpRun (by assumption)])
        | (erw [callRun _ (by omega) (by assumption) (by assumption)
              (by first | exact .inl (by assumption) | exact .inr (by assumption)) (by assumption)])
        | apply φ.afterCheck; intro _ _
        | (apply bind_congr; intro _)
        | split
        | simp (disch := omega) only [(φ.except Stuck).map_bind, (φ.except Stuck).map_pure,
            φ.except_liftExcept, φ.except_lift, φ.except_inFrame frame,
            h.denote member here, h.exit member here, h.pick member here, hx', afterTail]

/-- Frame entry and a return preserve the same reachable-operation correspondence. -/
theorem Func.run_map_reachable {M : Module d} {active : Func d → Prop}
    (h : φ.MapsReachable M active) (hx : φ.MapsExtCall (d := d)) (frame : φ.MapsFrame)
    (f : Func d) (member : active f) (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    (φ.except Stuck).map (f.run M (m := m) args fuel) = f.run M (m := n) args fuel := by
  unfold Func.run
  apply φ.afterCheck
  rintro ⟨body, env⟩ entered
  have ops : ∀ o ∈ body, o ∈ f.allOps := by
    intro o ho
    obtain ⟨b, hb, ho'⟩ := (Func.enter_ops entered).1 o ho
    exact Func.mem_allOps hb ho'
  simp only [(φ.except Stuck).map_bind, φ.except_inFrame frame,
    Func.runOps_map_reachable φ h hx frame fuel f member env body ops]
  apply bind_congr
  intro result
  cases result <;> exact (φ.except Stuck).map_pure _

end Koan
