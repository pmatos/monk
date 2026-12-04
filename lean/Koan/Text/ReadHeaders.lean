import Koan.Text.ReadFunc

/-! # Reading the printed module headers

The dialect set, optional quoted target and data layout read back in order.
A nested module owns its dialect set and target and shares its parent's data layout.
-/

namespace Koan

open Text

/-- `readDialectName` reads a word as the name it is, before any token. -/
theorem readDialectName_reads (x : Name) :
    Reads readDialectName id x [.word x] (fun _ => True) := by
  intro ts rest h _
  take_tok h
  exact ⟨x, _, rfl, rfl, h⟩

/-- `readDialects` reads the tokens of a module's dialect set as the set,
before any token but a comma and the word `dialects`. -/
theorem readDialects_reads (ns : List Name) :
    Reads readDialects id ns (dialectsTokens ns) (fun t => t ≠ .comma ∧ t ≠ .word "dialects") := by
  intro ts rest h hs
  cases ns with
  | nil =>
    simp only [dialectsTokens, List.isEmpty_nil, ite_true, List.nil_append] at h
    rw [readDialects.eq_2 _ fun p ts' he => not_cons_of_head h (fun u hu => (hs u hu).2) p ts' he]
    exact ⟨[], _, rfl, rfl, h⟩
  | cons n ns =>
    simp only [dialectsTokens, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.map_cons,
      intercalate_cons, List.cons_append, List.nil_append] at h
    take_tok h
    take_tok h
    have hm := Reads.more (item := readDialectName) (f := id) (g := id)
      (toks := fun x => [Tok.word x]) (stop := fun _ => True) trivial
      (stop' := fun t => t ≠ .comma ∧ t ≠ .word "dialects") (fun t ht => ⟨trivial, ht.1⟩) (xs := ns) (fun x _ => readDialectName_reads x)
    obtain ⟨xs, ⟨r, hr⟩, h₁, h₂, h₃⟩ := hm _ rest
      (by simpa [List.flatMap_map] using h) hs
    rw [readDialects.eq_1]
    simp only [readDialectName, ok_bind, h₁]
    exact ⟨_, _, rfl, by simpa using h₂, h₃⟩

/-- A printed target header reads back before the remaining module tokens. -/
theorem readTarget_reads (target : Option String) (ts : List Token) (rest : List Tok)
    (h : ts.map (·.tok) = targetTokens target ++ rest)
    (hs : ∀ t ∈ rest.head?, t ≠ .word "target") :
    ∃ r, readTarget "module" ts = (target, r) ∧ r.1.map (·.tok) = rest := by
  cases target with
  | none =>
    simp only [targetTokens, List.nil_append] at h
    have hn := not_cons_of_head h hs
    simp only [readTarget, ↓reduceIte]
    split
    · exact (hn _ _ rfl).elim
    · exact ⟨_, rfl, h⟩
  | some target =>
    simp only [targetTokens, List.cons_append, List.nil_append] at h
    take_tok h
    take_tok h
    exact ⟨_, rfl, h⟩

/-- `readLayout` reads the tokens of a data layout as the attributes that
its entries write, before any token but a comma, `(` and the word
`layout`. -/
theorem readLayout_reads (l : DataLayout) :
    Reads readLayout (List.map eraseAt) (l.map (·.attr, TextPos.zero)) (layoutTokens l)
      (fun t => t ≠ .comma ∧ t ≠ .lparen ∧ t ≠ .word "layout") := by
  intro ts rest h hs
  cases l with
  | nil =>
    simp only [layoutTokens, List.isEmpty_nil, ite_true, List.nil_append] at h
    rw [readLayout.eq_2 _ fun p ts' he => not_cons_of_head h (fun u hu => (hs u hu).2.2) p ts' he]
    exact ⟨[], _, rfl, rfl, h⟩
  | cons e es =>
    simp only [layoutTokens, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.map_cons,
      intercalate_cons, flatMap_comma_map, List.cons_append, List.append_assoc] at h
    take_tok h
    replace h := readType_reads (MemLayout.attr_isType e) _ _ h
      (head?_append _ (by cases es <;> simp) fun t ht => (hs t ht).2.1)
    obtain ⟨⟨a, q⟩, ⟨r₁, hr₁⟩, hT, hT', h⟩ := h
    replace h := Reads.more (stop := (· ≠ .lparen)) (by decide)
      (stop' := fun t => t ≠ .comma ∧ t ≠ .lparen ∧ t ≠ .word "layout")
      (fun t ht => ⟨ht.2.1, ht.1⟩)
      (fun y _ => readType_reads (MemLayout.attr_isType y)) _ _ h hs
    obtain ⟨more, r, hM, hM', h⟩ := h
    rw [readLayout.eq_1]
    simp only [hT, ok_bind, hM]
    exact ⟨_, _, rfl, by simp [hT', hM'], h⟩

end Koan
