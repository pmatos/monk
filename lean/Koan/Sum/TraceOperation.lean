import Koan.Sum.Trace
import Koan.Execution.TraceFinite
import Koan.Execution.TraceMemPaths

/-! Mapping the typed results and acts of an operation into a dialect sum
preserves the paths, event order and finite outcomes at fixed answers. -/

namespace Koan

namespace TraceEnd

/-- Inject an operation's results and acts, retaining its state or fault. -/
def inject (f : α → β) (g : A → B) : TraceEnd A σ α → TraceEnd B σ β
  | .ok (v, t, s) => .ok (f v, t.map g, s)
  | .error (r, t) => .error (r, t.map g)

end TraceEnd

theorem TraceEnd.flatMap_one (f : A → B) (t : List A) : t.flatMap (fun a => [f a]) = t.map f := by
  induction t <;> simp_all

/-- Injecting each act and result gives exactly the injected outcome of the
original rule, including the trace prefix on a fault. -/
theorem TraceM.inject_iff (f : α → β) (g : A → B) (x : TraceM A σ α) (s : σ) (e : TraceEnd B σ β) :
    TraceM.mapActs (fun a => [g a]) (f <$> x) s e ↔ ∃ z, x s z ∧ e = z.inject f g := by
  simp only [← bind_pure_comp]
  constructor
  · rintro ⟨_, hx, rfl⟩
    rcases (TraceM.bind_apply _ _ _ _).1 hx with ⟨v, t, u, _, h, hp, rfl⟩ | ⟨r, t, h, rfl⟩
    · cases hp
      exact ⟨_, h, by simp [TraceEnd.inject, TraceEnd.mapActs, TraceEnd.after, TraceEnd.flatMap_one]⟩
    · exact ⟨_, h, by simp [TraceEnd.inject, TraceEnd.mapActs, TraceEnd.flatMap_one]⟩
  · rintro ⟨(⟨r, t⟩ | ⟨v, t, u⟩), hx, rfl⟩
    · exact ⟨_, (TraceM.bind_apply ..).2 (.inr ⟨_, _, hx, rfl⟩),
        by simp [TraceEnd.inject, TraceEnd.mapActs, TraceEnd.flatMap_one]⟩
    · exact ⟨_, (TraceM.bind_apply ..).2 (.inl ⟨_, _, _, _, hx, rfl, rfl⟩),
        by simp [TraceEnd.inject, TraceEnd.mapActs, TraceEnd.after, TraceEnd.flatMap_one]⟩

/-- Mapping an operation's results on both sides preserves its silent paths. -/
theorem MemoryTrace.FollowsMem.mapResult (f : α → β) {x : MemoryTrace.MemoryMonad N w α}
    {y : MemoryTrace.TracedMonad A N w α} (h : MemoryTrace.FollowsMem x y) :
    MemoryTrace.FollowsMem (f <$> x) (f <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact h.bind fun a => MemoryTrace.FollowsMem.pureVal (f a)

/-- Relabeling the acts leaves every silent path silent, including faults. -/
theorem MemoryTrace.FollowsMem.mapActs (g : A → List B) {x : MemoryTrace.MemoryMonad N w α}
    {y : MemoryTrace.TracedMonad A N w α} (h : MemoryTrace.FollowsMem x y) :
    MemoryTrace.FollowsMem x (TraceM.mapActs g y) :=
  ⟨fun s a t hx => ⟨_, h.ok s a t hx, rfl⟩,
   fun s r hr hx => ⟨_, h.ub s r hr hx, rfl⟩⟩

theorem TraceEnd.inject_list_refines [HRefinement A A] [HRefinement B B] (g : A → B)
    (hg : ∀ {a b}, a ⊑ b → g a ⊑ g b) : ∀ {t u : List A}, t ⊑ u → t.map g ⊑ u.map g
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, rest⟩ => ⟨hg h, TraceEnd.inject_list_refines g hg rest⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem TraceEnd.Allows.inject [HRefinement A A] [HRefinement B B] [HRefinement σ σ]
    {r : α → α → Prop} {q : β → β → Prop} (f : α → β) (g : A → B)
    (hf : ∀ {a b}, r a b → q (f a) (f b)) (hg : ∀ {a b}, a ⊑ b → g a ⊑ g b)
    {x y : TraceEnd A σ α} (h : x.Allows r y) : (x.inject f g).Allows q (y.inject f g) := by
  cases x with
  | ok x =>
    cases y with
    | error => exact h.elim
    | ok y => exact ⟨hf h.1, TraceEnd.inject_list_refines g hg h.2.1, h.2.2⟩
  | error x =>
    obtain ⟨u, hu, hp⟩ := h
    cases y <;> exact ⟨u.map g, TraceEnd.inject_list_refines g hg hu, hp.map g⟩

/-- The answer stream of a sum restricts to the left dialect's answers. -/
theorem TraceFinitelyMany.injectLeft {x : TraceM (Act E Ans) σ α} (f : α → β)
    (h : TraceFinitelyMany x) :
    TraceFinitelyMany (TraceM.mapActs (fun a => [Act.inl (E₂ := E') (A₂ := Ans') a]) (f <$> x)) := by
  intro s ans
  obtain ⟨xs, hxs⟩ := h s (fun i => (ans i).bind Sum.getLeft?)
  refine ⟨xs.map fun (v, t, u) => (f v, t.map Act.inl, u), ?_⟩
  intro v t u hx ha
  obtain ⟨(⟨r, t₀⟩ | ⟨a, t₀, s₀⟩), h₀, he⟩ := (TraceM.inject_iff ..).1 hx
  · cases he
  cases he
  refine List.mem_map.mpr ⟨_, hxs _ _ _ h₀ ?_, rfl⟩
  intro i act hi
  have hh := ha i act.inl (by simp [List.getElem?_map, hi])
  simp [hh, Act.inl]

/-- A sum's calls do the default at the places of a signature in the traced
layer when each side's do. -/
instance Dialect.sum.traceHooksDefault {base e : Dialect} [TyDenote base.Ty] [TyDenote e.Ty]
    [DialectSignature base] [DialectSignature (base.over e)] [DialectEffects base]
    [DialectEffects (base.over e)] [DialectMemOver base e] [DialectTrace base]
    [DialectTrace (base.over e)] [h₁ : TraceHooksDefault base] [h₂ : TraceHooksDefault (base.over e)] :
    TraceHooksDefault (base ⊞ e) where
  traceAt lay ρ L :=
    have hb := h₁.traceAt lay (ρ ∘ DialectMemOver.ofBase) L
    have he := h₂.traceAt lay ρ L
    letI := DialectTrace.traceAt (d := base ⊞ e) lay ρ L
    { resultSlot := fun
        | as, .inl t => (congrArg (TraceM.mapActs _) (hb.resultSlot as t)).trans (TraceM.mapActs_pure _ _)
        | as, .inr t =>
          (congrArg (TraceM.mapActs _) (he.resultSlot as (.inr t))).trans (TraceM.mapActs_pure _ _)
      enterArg := fun
        | as, .inl t, x => (congrArg (TraceM.mapActs _) (hb.enterArg as t x)).trans (TraceM.mapActs_pure _ _)
        | as, .inr t, x =>
          (congrArg (TraceM.mapActs _) (he.enterArg as (.inr t) x)).trans (TraceM.mapActs_pure _ _)
      leaveResult := fun
        | as, .inl t, slot, x =>
          (congrArg (TraceM.mapActs _) (hb.leaveResult as t slot x)).trans (TraceM.mapActs_pure _ _)
        | as, .inr t, slot, x =>
          (congrArg (TraceM.mapActs _) (he.leaveResult as (.inr t) slot x)).trans
            (TraceM.mapActs_pure _ _) }

end Koan
