import Koan.Text.ReadFunc
import Koan.Text.ReadHeaders
import Koan.Text.ReadTable

/-!
# Reading a printed module

A module’s dialect set, target and data layout read back before its items. The word
`locs` starts the location table, which ends before `eof`. A
function, an item of a dialect's kind, an aggregate's layout and a global,
which are written as such items of kind `aggregate` and `global`, read back
as the previous sections show, and so does an external declaration, which
is written as the header of a function with no blocks after the kind
`extern`. A nested module reads
back the same way as a module, its dialect set and then its items, before
the `}` that closes its body; the reader of items and the reader of an item
are proved together, by induction on the items.

The result is the grammar step: on any tokens that hold the module's
tokens, then `eof`, at any positions, the reader of a module gives a tree
that is the module's tree once its positions are erased. It needs only that
each type the module writes is written as a type, and that its location
table is within the limits; the names of its dialect set are read as any
words. A well-formed module has both, so with lexing
printed text the first two steps of the parser read its printed text as its
tree, and so do they for a valid module. The last step decodes that tree,
and gives the module back, in the sections that follow.
-/

namespace Koan

open Text

variable {d : Dialect} [DialectText d]

/-- The word that starts an item: its kind. -/
def Item.kind : Item d → String
  | .func _ => "func"
  | .module .. => "module"
  | .dialect i => i.kind
  | .aggregate _ => "aggregate"
  | .global _ => "global"
  | .extern _ => "extern"

theorem Item.tokens_eq (i : Item d) : i.tokens = .word i.kind :: i.tokens.tail := by
  cases i <;> rfl

mutual
/-- Each type that an item writes is written as a type, at any depth, and
the kind of an item of a dialect's kind is a word of a dialect. -/
def Item.TypesWritable : Item d → Prop
  | .func f => ∀ t ∈ f.types, (tyAttr t).IsType
  | .module _ _ is _ => Item.TypesWritableList is
  | .dialect i => isDialectWord i.kind ∧ ∀ t ∈ i.types, (tyAttr t).IsType
  | .aggregate _ => True
  | .global _ => True
  | .extern e => ∀ t ∈ e.func.types, (tyAttr t).IsType

/-- Each type that these items write is written as a type. -/
def Item.TypesWritableList : List (Item d) → Prop
  | [] => True
  | i :: is => i.TypesWritable ∧ Item.TypesWritableList is
end

theorem Item.typesWritableList_iff : ∀ is : List (Item d),
    Item.TypesWritableList is ↔ ∀ i ∈ is, i.TypesWritable
  | [] => by simp [Item.TypesWritableList]
  | i :: is => by simp [Item.TypesWritableList, Item.typesWritableList_iff is]

/-- The tokens of items, then tokens that start with `P`, start with a word
that is the kind of an item, or with `P`. -/
theorem head_items (is : List (Item d)) (rest : List Tok) (P : Tok → Prop)
    (hk : P (.word "func") ∧ P (.word "module") ∧ P (.word "aggregate") ∧ P (.word "global") ∧
      P (.word "extern") ∧ ∀ w, isDialectWord w → P (.word w))
    (hw : ∀ i ∈ is.head?, i.TypesWritable) (hr : ∀ t ∈ rest.head?, P t) :
    ∀ t ∈ (Item.tokensList is ++ rest).head?, P t := by
  cases is with
  | nil => simpa [Item.tokensList] using hr
  | cons i _ =>
    have hi := hw i rfl
    cases i <;> simp [Item.tokensList, Item.tokens, Func.tokens, DialectItem.tokens,
      Aggregate.item, Global.item, Extern.tokens, hk]
    exact hk.2.2.2.2.2 _ hi.1

/-- A word of a dialect is neither `dialects`, `locs` nor `layout`. -/
theorem isDialectWord_not_reserved {w : String} (h : isDialectWord w) :
    w ≠ "dialects" ∧ w ≠ "locs" ∧ w ≠ "layout" :=
  ⟨by rintro rfl; exact absurd h (by decide), by rintro rfl; exact absurd h (by decide),
    by rintro rfl; exact absurd h (by decide)⟩

/-- What ends a list of items: the word `locs` at the top of a module, and
`}` in the body of an item. -/
def itemsEnd (top : Bool) (t : Tok) : Prop := if top then t = .word "locs" else t = .rbrace

mutual
/-- `readItem` reads the tokens of an item after its kind as the item's
tree, when each type it writes is written as a type. -/
theorem Item.reads : ∀ i : Item d, i.TypesWritable → ∀ p,
    Reads (readItem i.kind p) SItem.erase i.tree i.tokens.tail (fun _ => True)
  | .func f, ht, p => Func.reads f ht p
  | .dialect i, ht, p => DialectItem.reads i ht.2 p
  | .aggregate a, _, p => DialectItem.reads a.item (fun _ h => by
      simp [Aggregate.item, DialectItem.types] at h) p
  | .global g, _, p => DialectItem.reads (g.item (d := d)) (fun _ h => by
      simp [Global.item, DialectItem.types] at h) p
  | .extern e, ht, p => by
    cases h : e.nocallback with
    | false =>
      simpa [Item.kind, Item.tree, Item.tokens, Extern.tree, Extern.tokens, h] using
        Func.readsAs "extern" e.func ht p none (by simp)
    | true =>
      simpa [Item.kind, Item.tree, Item.tokens, Extern.tree, Extern.tokens, h] using
        Func.readsAs "extern" e.func ht p (some "nocallback") (by simp [itemModifier])
  | .module name ds is target, ht, p => by
    have his := Item.readsList false is ht
    rintro ts rest h -
    simp only [Item.tokens, List.tail_cons, List.cons_append, List.append_assoc] at h
    take_tok h
    take_tok h
    rw [readItem.eq_def]
    simp only [readItemName, After.next, After.here, expect_cons, ok_bind]
    -- No parameters, since `)` follows the `(`.
    refine bind_reads (fun v => v.1 = ([], none) ∧ v.2.1.map (·.tok) = .rparen :: .lbrace ::
      (dialectsTokens ds ++ (targetTokens target ++ (Item.tokensList is ++ .rbrace :: rest)))) ?_ ?_
    · split
      case h_1 => exact ⟨_, rfl, rfl, h⟩
      case h_2 hne =>
        take_tok h
        exact (hne _ _ _ rfl HEq.rfl).elim
    rintro ⟨sps, ⟨r₂, hr₂⟩⟩ ⟨rfl, h⟩
    take_tok h
    simp only [expect_cons, ok_bind]
    -- No results, since `{` follows the `)`.
    refine bind_reads (fun v => v.1 = [] ∧ v.2.1.map (·.tok) = .lbrace ::
      (dialectsTokens ds ++ (targetTokens target ++ (Item.tokensList is ++ .rbrace :: rest)))) ?_ ?_
    · split
      case h_1 => simp at h
      case h_2 => exact ⟨_, rfl, rfl, h⟩
    rintro ⟨srs, ⟨r₄, hr₄⟩⟩ ⟨rfl, h⟩
    -- No attributes, since `{` follows.
    replace h := readAttrs_reads [] _ _ h (by simp [Tok.startsAttr])
    obtain ⟨attrs, ⟨r₅, hr₅⟩, hA, hA', h⟩ := h
    obtain rfl : attrs = [] := List.map_eq_nil_iff.mp hA'
    take_tok h
    simp only [hA, ok_bind, expect_cons]
    -- The body: no blocks when `}` follows the `{`, and a dialect set and
    -- items otherwise, which start with a word.
    refine bind_reads (fun v => v.1.erase = moduleBody ds (Item.treeList is) target ∧
      v.2.1.map (·.tok) = .rbrace :: rest) ?_ ?_
    · by_cases he : ds = [] ∧ is = [] ∧ target = none
      · obtain ⟨rfl, rfl, rfl⟩ := he
        simp only [dialectsTokens, List.isEmpty_nil, ite_true, Item.tokensList, targetTokens,
          List.nil_append] at h
        split
        case h_1 w q tl _ _ => simp at h
        case h_2 =>
          obtain ⟨sbs, r, hB, hB', h⟩ := Block.readsList ([] : List (Block d))
            (by simp [Block.allBlocks]) _ _ h (by simp)
          simp only [hB, ok_bind]
          refine ⟨_, rfl, ?_, h⟩
          simp only [SBody.erase, moduleBody, Item.treeList, List.isEmpty_nil, and_self,
            Option.isNone_none, ite_true]
          simpa [Block.treeList] using hB'
      · obtain ⟨w, L, hL⟩ : ∃ w L,
            dialectsTokens ds ++ (targetTokens target ++ (Item.tokensList is ++ .rbrace :: rest)) = .word w :: L := by
          rcases ds with _ | ⟨x, xs⟩
          · cases target with
            | some => simp [dialectsTokens, targetTokens]
            | none =>
              rcases is with _ | ⟨i, is⟩
              · exact absurd ⟨rfl, rfl, rfl⟩ he
              · cases i <;> simp [dialectsTokens, targetTokens, Item.tokensList, Item.tokens,
                  Func.tokens, DialectItem.tokens, Aggregate.item, Global.item, Extern.tokens]
          · simp [dialectsTokens]
        rw [hL] at h
        obtain ⟨q, tl, rfl, h⟩ := map_tok_cons h
        dsimp only
        · have h' : (⟨.word w, q⟩ :: tl : List Token).map (·.tok) =
              dialectsTokens ds ++ (targetTokens target ++ (Item.tokensList is ++ .rbrace :: rest)) := by
            rw [hL]; simp [h]
          have hst : ∀ t ∈ (Item.tokensList is ++ .rbrace :: rest).head?,
              t ≠ .comma ∧ t ≠ .word "dialects" ∧ t ≠ .word "target" :=
            head_items _ _ _ ⟨by simp, by simp, by simp, by simp, by simp, fun w hw => by
              have hn : w ≠ "target" := by rintro rfl; exact absurd hw (by decide)
              simp [(isDialectWord_not_reserved hw).1, hn]⟩
              (fun i hi => by
                cases is with
                | nil => cases hi
                | cons j _ => cases hi; exact ht.1) (by simp)
          obtain ⟨ns, ⟨r, hr⟩, hD, hD', h⟩ := readDialects_reads ds _ _ h' <|
            head?_append _ (by cases target <;> simp [targetTokens])
              fun t ht => ⟨(hst t ht).1, (hst t ht).2.1⟩
          obtain ⟨rt, hT, h⟩ := readTarget_reads target r _ h fun t ht => (hst t ht).2.2
          have hrest : (readTarget "module" r).2.1.map (·.tok) =
              Item.tokensList is ++ .rbrace :: rest := by rw [hT]; exact h
          obtain ⟨sis, ⟨r', hr'⟩, hI, hI', h⟩ := his _ _ hrest (by simp [itemsEnd])
          simp only [hD, ok_bind, Item.kind, hI]
          refine ⟨_, rfl, ?_, h⟩
          obtain rfl : ns = ds := hD'
          have hne : ¬(ns.isEmpty = true ∧ (Item.treeList is).isEmpty = true ∧ target.isNone = true) := by
            rcases ns with _ | _ <;> rcases is with _ | _ <;> simp_all [Item.treeList]
          simp only [SBody.erase, moduleBody, hne, ite_false, hI', hT]
    rintro ⟨body, ⟨r₇, hr₇⟩⟩ ⟨hB, h⟩
    take_tok h
    simp only [expect_cons, ok_bind]
    exact ⟨_, _, rfl, by simp [SItem.erase, Item.tree, Item.kind, hB], h⟩

/-- `readItems` reads the tokens of items as their trees, before the word
`locs` at the top of a module, or before `}` in a body. -/
theorem Item.readsList (top : Bool) : ∀ is : List (Item d), Item.TypesWritableList is →
    Reads (readItems top) SItem.eraseList (Item.treeList is) (Item.tokensList is) (itemsEnd top)
  | [], _, ts, rest, h, hs => by
    simp only [Item.tokensList, List.nil_append] at h
    match ts, h with
    | [], h =>
      rw [readItems.eq_2 _ _ fun _ _ _ he => by simp at he]
      exact ⟨[], _, rfl, rfl, h⟩
    | ⟨t, p⟩ :: ts', h =>
      have ht : itemsEnd top t := hs t (by simp [← h])
      cases top with
      | true =>
        obtain rfl : t = .word "locs" := ht
        rw [readItems.eq_1]
        exact ⟨[], _, rfl, rfl, h⟩
      | false =>
        obtain rfl : t = .rbrace := ht
        rw [readItems.eq_2 _ _ fun _ _ _ he => by simp at he]
        exact ⟨[], _, rfl, rfl, h⟩
  | i :: is, ht, ts, rest, h, hs => by
    obtain ⟨hi, his⟩ := ht
    have hr := Item.reads i hi
    have hrs := Item.readsList top is his
    simp only [Item.tokensList, List.append_assoc] at h
    rw [Item.tokens_eq i, List.cons_append] at h
    take_pos h p
    obtain ⟨si, ⟨r, hr'⟩, h₁, h₂, h₃⟩ := hr p _ (Item.tokensList is ++ rest) h fun _ _ => trivial
    obtain ⟨sis, ⟨r', hr''⟩, h₄, h₅, h₆⟩ := hrs r rest h₃ hs
    have hk : ¬(top = true ∧ i.kind = "locs") := by
      cases i <;> simp [Item.kind]
      exact fun _ => (isDialectWord_not_reserved hi.1).2.1
    rw [readItems.eq_1]
    simp only [hk, ↓reduceIte, h₁, ok_bind, h₄]
    exact ⟨_, _, rfl, by simp [SItem.eraseList, Item.treeList, h₂, h₅], h₆⟩
end

/-- The grammar step: on the tokens of a module, then `eof`, at any
positions, `readModule` gives the module's tree, up to positions, when each
type the module writes is written as a type and its location table is
within the limits. -/
theorem readModule_tokens {m : Module d}
    (ht : ∀ i ∈ m.items, i.TypesWritable) (hl : m.locs.InLimits)
    {ts : List Token} (h : ts.map (·.tok) = m.tokens ++ [.eof]) :
    ∃ s, readModule ts = .ok s ∧ s.erase = m.tree := by
  simp only [Module.tokens, List.append_assoc] at h
  rw [← Item.tokensList_eq_flatMap] at h
  have hI : ∀ t ∈ (Item.tokensList m.items ++ (m.locs.tokens ++ [Tok.eof])).head?,
      t ≠ .comma ∧ t ≠ .lparen ∧ t ≠ .word "dialects" ∧ t ≠ .word "layout" ∧ t ≠ .word "target" := by
    apply head?_append
    · simpa using head_items m.items []
        (fun t => t ≠ .comma ∧ t ≠ .lparen ∧ t ≠ .word "dialects" ∧ t ≠ .word "layout" ∧ t ≠ .word "target")
        ⟨by simp, by simp, by simp, by simp, by simp, fun w hw => by
          have hn : w ≠ "target" := by rintro rfl; exact absurd hw (by decide)
          simp [(isDialectWord_not_reserved hw).1, (isDialectWord_not_reserved hw).2.2, hn]⟩
        (fun i hi => ht i (List.mem_of_mem_head? hi)) (by simp)
    · simp [LocTable.tokens]
  have hL : ∀ t ∈ (layoutTokens m.layout ++
      (Item.tokensList m.items ++ (m.locs.tokens ++ [Tok.eof]))).head?,
      t ≠ .comma ∧ t ≠ .word "dialects" := by
    apply head?_append
    · unfold layoutTokens; split <;> simp
    · exact fun t ht => ⟨(hI t ht).1, (hI t ht).2.2.1⟩
  obtain ⟨ns, ⟨r₀, hr₀⟩, h₀, h₀', h₀''⟩ := readDialects_reads m.dialects ts _ h <|
    head?_append _ (by cases m.target <;> simp [targetTokens]) hL
  obtain ⟨rt, hT, hrest⟩ := readTarget_reads m.target r₀ _ h₀'' <|
    head?_append _ (by unfold layoutTokens; split <;> simp) fun t ht => (hI t ht).2.2.2.2
  obtain ⟨es, ⟨r₁, hr₁⟩, h₁, h₁', h₁''⟩ := readLayout_reads m.layout rt.1 _ hrest
    fun t ht => ⟨(hI t ht).1, (hI t ht).2.1, (hI t ht).2.2.2.1⟩
  obtain ⟨items, ⟨r, hr⟩, h₂, h₂', h₃⟩ := Item.readsList true m.items
    ((Item.typesWritableList_iff _).mpr ht) r₁ _ h₁'' (by simp [LocTable.tokens, itemsEnd])
  have h₃' : r.map (·.tok) = .word "locs" :: (m.locs.tokens.tail ++ [.eof]) := by
    simpa [LocTable.tokens] using h₃
  obtain ⟨q, r', rfl, -⟩ := map_tok_cons h₃'
  obtain ⟨locs, ⟨r₂, hr₂⟩, h₄, h₅, h₆⟩ := LocTable.reads m.locs hl _ [.eof] h₃ fun _ _ => trivial
  take_tok h₆
  rw [readModule.eq_1]
  simp only [h₀, ok_bind]
  rw [hT]
  simp only [h₁, h₂, h₄, ok_bind, expect_cons]
  exact ⟨_, rfl, by
    simp [SModule.erase, Module.tree, ← h₀', h₁', ← Item.treeList_eq_map, h₂', ← h₅]⟩

variable [DialectSignature d]

mutual
/-- Each type that a well-formed item writes is written as a type. -/
theorem Item.WellFormed.typesWritable : ∀ {i : Item d}, i.WellFormed → i.TypesWritable
  | .func _, h => fun t ht => (Func.WellFormed.types h t ht).1
  | .module _ _ _ _, h => Item.WellFormed.typesWritableList h.2
  | .dialect _, h => ⟨h.kind, fun t ht => (h.types t ht).1⟩
  | .aggregate _, _ => trivial
  | .global _, _ => trivial
  | .extern _, h => fun t ht => (Func.WellFormed.types h t ht).1

/-- Each type that well-formed items write is written as a type. -/
theorem Item.WellFormed.typesWritableList : ∀ {is : List (Item d)}, Item.WellFormedList is →
    Item.TypesWritableList is
  | [], _ => trivial
  | _ :: _, h => ⟨Item.WellFormed.typesWritable h.1, Item.WellFormed.typesWritableList h.2⟩
end

/-- The grammar step for a well-formed module: each type it writes is
written as a type, and its location table is within the limits. -/
theorem Module.WellFormed.readModule_tokens {m : Module d} (h : m.WellFormed) {ts : List Token}
    (hts : ts.map (·.tok) = m.tokens ++ [.eof]) :
    ∃ s, readModule ts = .ok s ∧ s.erase = m.tree :=
  Koan.readModule_tokens (fun i hi => (h.items i hi).typesWritable) h.locs hts

/-- The first two steps of the parser read the printed text of a
well-formed module as the module's tree, up to positions. -/
theorem Module.WellFormed.read_print {m : Module d} (h : m.WellFormed) :
    ∃ ts s, lex m.print = .ok ts ∧ readModule ts = .ok s ∧ s.erase = m.tree := by
  obtain ⟨ts, h₁, h₂⟩ := h.lex_print
  obtain ⟨s, h₃, h₄⟩ := h.readModule_tokens h₂
  exact ⟨ts, s, h₁, h₃, h₄⟩

/-- The first two steps of the parser read the printed text of a valid
module of a dialect with lawful text as the module's tree. -/
theorem Module.Valid.read_print [DialectValidation d] [LawfulDialectText d] {m : Module d}
    (h : m.Valid) : ∃ ts s, lex m.print = .ok ts ∧ readModule ts = .ok s ∧ s.erase = m.tree :=
  (validIsWellFormed m h).read_print

end Koan
