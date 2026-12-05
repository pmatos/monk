import Koan.Execution.ReachMorphism

/-! The call closure determines which operation rules an entry uses. A
named call adds its callee. An indirect call may select any function of the
table, so once the closure contains one, every function counts as reached. -/

namespace Koan

variable {d : Dialect} [DialectSignature d] [DialectCall d]

def Func.hasOp (test : d.Op → Bool) (f : Func d) : Bool := f.allOps.any (fun o => test o.op)

/-- Whether an op of the function selects its callee when it runs. -/
def Func.picks (f : Func d) : Bool := f.allOps.any Operation.picks

/-- Whether the entry, or a function its named calls reach, has an indirect call. -/
def SymbolTable.reachesPick (t : SymbolTable d) (f : Func d) : Bool :=
  f.picks || (t.reach (t.callees f) []).any fun n => (t.func? n).any Func.picks

def SymbolTable.reachesOp (test : d.Op → Bool) (t : SymbolTable d) (f : Func d) : Bool :=
  f.hasOp test || (t.reach (t.callees f) []).any (fun n => (t.func? n).any (Func.hasOp test)) ||
    (t.reachesPick f && t.funcs.any (Func.hasOp test))

omit [DialectSignature d] [DialectCall d] in
theorem SymbolTable.any_func?_eq_false {P : Func d → Bool} (t : SymbolTable d) (names : List Name) :
    names.any (fun n => (t.func? n).any P) = false ↔
      ∀ name ∈ names, ∀ g, t.func? name = some g → P g = false := by
  simp only [List.any_eq_false]
  constructor
  · intro h name member g lookup
    simpa [lookup] using h name member
  · intro h name member
    cases lookup : t.func? name with
    | none => simp
    | some g => simp [h name member g lookup]

theorem SymbolTable.reachesOp_eq_false (test : d.Op → Bool) (t : SymbolTable d) (f : Func d) :
    t.reachesOp test f = false ↔ f.hasOp test = false ∧
      (∀ name ∈ t.reach (t.callees f) [], ∀ g, t.func? name = some g → g.hasOp test = false) ∧
      (t.reachesPick f = true → ∀ g ∈ t.funcs, g.hasOp test = false) := by
  rw [reachesOp, Bool.or_eq_false_iff, Bool.or_eq_false_iff, any_func?_eq_false,
    Bool.and_eq_false_iff, List.any_eq_false]
  simp only [Bool.not_eq_true]
  constructor
  · rintro ⟨⟨entry, dependencies⟩, rest⟩
    refine ⟨entry, dependencies, fun picks => ?_⟩
    rcases rest with none | all
    · rw [none] at picks; cases picks
    · exact all
  · rintro ⟨entry, dependencies, rest⟩
    refine ⟨⟨entry, dependencies⟩, ?_⟩
    cases picks : t.reachesPick f
    · exact .inl rfl
    · exact .inr (rest picks)

/-- The active entry, every function its named calls reach, and, once one
of those has an indirect call, every function of the table. -/
def StaticReach (M : Module d) (entry f : Func d) : Prop :=
  f = entry ∨ (∃ name ∈ M.table.reach (M.table.callees entry) [], M.func? name = some f) ∨
    (M.table.reachesPick entry = true ∧ ∃ name, M.func? name = some f)

theorem StaticReach.quiet (test : d.Op → Bool) {M : Module d} {entry f : Func d}
    (root : M.table.reachesOp test entry = false) (here : StaticReach M entry f)
    {o : Operation d} (member : o ∈ f.allOps) : test o.op = false := by
  obtain ⟨entryQuiet, calleesQuiet, tableQuiet⟩ := (SymbolTable.reachesOp_eq_false test M.table entry).1 root
  have quiet : f.hasOp test = false := by
    rcases here with rfl | ⟨name, named, found⟩ | ⟨picks, name, found⟩
    · exact entryQuiet
    · exact calleesQuiet name named f found
    · exact tableQuiet picks f (List.mem_of_find?_eq_some found)
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp quiet o member)

/-- A function of the closure with an indirect call makes the closure reach
an indirect call. -/
theorem StaticReach.reachesPick {M : Module d} {entry f : Func d} (here : StaticReach M entry f)
    {o : Operation d} (member : o ∈ f.allOps) (picks : o.picks = true) :
    M.table.reachesPick entry = true := by
  have own : f.picks = true := List.any_eq_true.mpr ⟨o, member, picks⟩
  rcases here with rfl | ⟨name, named, found⟩ | ⟨done, _⟩
  · simp [SymbolTable.reachesPick, own]
  · have found' : M.table.func? name = some f := found
    simp only [SymbolTable.reachesPick, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨name, named, by simp [found', own]⟩
  · exact done

theorem StaticReach.callee {M : Module d} {entry f g : Func d}
    (here : StaticReach M entry f) {o : Operation d} (member : o ∈ f.allOps)
    {name} (found : M.func? name = some g) (nonterm : isTerminator o.op = false)
    (call : callee? o.op = some (.fixed name) ∨ callee? o.op = some .picked) :
    StaticReach M entry g := by
  obtain fixed | picked := call
  · have exists_ : (M.table.func? name).isSome := Option.isSome_iff_exists.mpr ⟨g, found⟩
    have direct : name ∈ M.table.callees f :=
      SymbolTable.mem_callees.mpr ⟨exists_, o, member, Operation.call?_of nonterm fixed⟩
    rcases here with rfl | ⟨prev, visited, prevFound⟩ | ⟨picks, _⟩
    · exact Or.inr (Or.inl ⟨name, SymbolTable.mem_reach (.inr ⟨direct, exists_⟩), found⟩)
    · exact Or.inr (Or.inl ⟨name, SymbolTable.reach_closed (fun _ inNil => by cases inNil)
        prev visited f prevFound name direct, found⟩)
    · exact Or.inr (Or.inr ⟨picks, name, found⟩)
  · have picks : o.picks = true := by simp [Operation.picks, nonterm, picked]
    exact Or.inr (Or.inr ⟨here.reachesPick member picks, name, found⟩)

variable [TyDenote d.Ty] [DecidableEq d.Ty] {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
    [MonadFrame m] [MonadFrame n] [DialectDenote d m] [DialectDenote d n]
    [DialectExtCall d m] [DialectExtCall d n]

/-- When the two interpretations agree outside the selected instructions,
they give the same run to an entry that cannot reach a selected instruction. -/
theorem Func.run_map_of_no_reachable_op (φ : MonadMorphism m n) (M : Module d)
    (f : Func d) (test : d.Op → Bool)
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
     fun {_} active {_} member {_ _} found nonterm call => StaticReach.callee active member found nonterm call⟩
    external frames f (.inl rfl) args fuel

end Koan
