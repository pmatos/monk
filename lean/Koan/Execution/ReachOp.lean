import Koan.Execution.ReachMorphism

/-! The static call closure determines which operation rules an entry uses
in dialects whose call sites all name their callee. -/

namespace Koan

variable {d : Dialect} [DialectSignature d] [DialectCall d]

def Func.hasOp (test : d.Op → Bool) (f : Func d) : Bool := f.allOps.any (fun o => test o.op)

def SymbolTable.reachesOp (test : d.Op → Bool) (t : SymbolTable d) (f : Func d) : Bool :=
  f.hasOp test || (t.reach (t.callees f) []).any fun n => (t.func? n).any (Func.hasOp test)

theorem SymbolTable.reachesOp_eq_false (test : d.Op → Bool) (t : SymbolTable d) (f : Func d) :
    t.reachesOp test f = false ↔ f.hasOp test = false ∧
      ∀ name ∈ t.reach (t.callees f) [], ∀ g, t.func? name = some g → g.hasOp test = false := by
  simp only [reachesOp, Bool.or_eq_false_iff, List.any_eq_false]
  constructor
  · rintro ⟨entry, dependencies⟩
    exact ⟨entry, fun name member g lookup => by simpa [lookup] using dependencies name member⟩
  · rintro ⟨entry, dependencies⟩
    refine ⟨entry, fun name member => ?_⟩
    cases lookup : t.func? name with
    | none => simp
    | some g => simp [dependencies name member g lookup]

/-- The active entry and every function called transitively from it. -/
def StaticReach (M : Module d) (entry f : Func d) : Prop :=
  f = entry ∨ ∃ name ∈ M.table.reach (M.table.callees entry) [], M.func? name = some f

theorem StaticReach.quiet (test : d.Op → Bool) {M : Module d} {entry f : Func d}
    (root : M.table.reachesOp test entry = false) (here : StaticReach M entry f)
    {o : Operation d} (member : o ∈ f.allOps) : test o.op = false := by
  obtain ⟨entryQuiet, calleesQuiet⟩ := (SymbolTable.reachesOp_eq_false test M.table entry).1 root
  have quiet : f.hasOp test = false := by
    rcases here with rfl | ⟨name, named, found⟩
    · exact entryQuiet
    · exact calleesQuiet name named f found
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp quiet o member)

theorem StaticReach.callee (staticCalls : ∀ op : d.Op, callee? op ≠ some .picked) {M : Module d} {entry f g : Func d}
    (here : StaticReach M entry f) {o : Operation d} (member : o ∈ f.allOps)
    {name} (found : M.func? name = some g) (nonterm : isTerminator o.op = false)
    (call : callee? o.op = some (.fixed name) ∨ callee? o.op = some .picked) :
    StaticReach M entry g := by
  obtain fixed | picked := call
  · have exists_ : (M.table.func? name).isSome := Option.isSome_iff_exists.mpr ⟨g, found⟩
    have direct : name ∈ M.table.callees f :=
      SymbolTable.mem_callees.mpr ⟨exists_, o, member, Operation.call?_of nonterm fixed⟩
    refine Or.inr ⟨name, ?_, found⟩
    rcases here with rfl | ⟨prev, visited, prevFound⟩
    · exact SymbolTable.mem_reach (.inr ⟨direct, exists_⟩)
    · exact SymbolTable.reach_closed (fun _ inNil => by cases inNil)
        prev visited f prevFound name direct
  · exact (staticCalls o.op picked).elim

variable [TyDenote d.Ty] [DecidableEq d.Ty] {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    [MonadFrame m] [MonadFrame n] [DialectDenote d m] [DialectDenote d n]
    [DialectExtCall d m] [DialectExtCall d n]

/-- When the two interpretations agree outside the selected instructions,
they give the same run to an entry that cannot reach a selected instruction. -/
theorem Func.run_map_of_no_reachable_op (φ : MonadMorphism m n) (M : Module d)
    (f : Func d) (test : d.Op → Bool) (staticCalls : ∀ op : d.Op, callee? op ≠ some .picked)
    (quiet : M.table.reachesOp test f = false)
    (ordinary : ∀ op : d.Op, test op = false → ∀ args,
      φ.map (DialectDenote.denote (d := d) (m := m) op args) =
        DialectDenote.denote (d := d) (m := n) op args)
    (exit : ∀ op : d.Op, test op = false → ∀ args,
      φ.map (DialectDenote.exit (d := d) (m := m) op args) =
        DialectDenote.exit (d := d) (m := n) op args)
    (pick : ∀ op : d.Op, test op = false → ∀ good args,
      φ.map (DialectDenote.pick (d := d) (m := m) op good args) =
        DialectDenote.pick (d := d) (m := n) op good args)
    (external : φ.MapsExtCall (d := d)) (frames : φ.MapsFrame)
    (args : HVector toType (f.params.map (·.2))) (fuel : Nat) :
    (φ.except Stuck).map (f.run M (m := m) args fuel) = f.run M (m := n) args fuel :=
  Func.run_map_reachable φ (active := StaticReach M f)
    ⟨fun {_} active {_} member => ordinary _ (StaticReach.quiet test quiet active member),
     fun {_} active {_} member => exit _ (StaticReach.quiet test quiet active member),
     fun {_} active {_} member => pick _ (StaticReach.quiet test quiet active member),
     fun {_} active {_} member {_ _} found nonterm call => StaticReach.callee staticCalls active member found nonterm call⟩
    external frames f (.inl rfl) args fuel

end Koan
