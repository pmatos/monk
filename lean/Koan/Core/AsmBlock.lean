import Koan.Core.Types
import Koan.Execution.Summary

/-!
# Inline assembly blocks

A target, a template and the target's constraint string identify the
assembly. Clobbers are names interpreted by that target. The last attribute
states the effects on which execution and lowering may rely
(ADR-2026-11-09-1552). Each memory name fits the core's address-space range.
-/

namespace Koan.Core

/-- An explicitly named core memory in a block's effect declaration. -/
abbrev AsmMemory := Fin (maxMemory + 1)

/-- One element of a block's explicit effects list. Assembly is a regular
operation with no successors. -/
inductive AsmEffect where
  | reads (ms : MemSet AsmMemory)
  | writes (ms : MemSet AsmMemory)
  | allocates (ms : MemSet AsmMemory)
  | mayUB
  | mayPoison
  | observable
  deriving Repr, DecidableEq

/-- The conservative declaration, or the individual terms as written.
An empty explicit list describes a pure block. -/
inductive AsmEffects where
  | all
  | explicit (terms : List AsmEffect)
  deriving Repr, DecidableEq

/-- The constant part of an assembly operation. Its operand and result
types are the operation's signature. -/
structure AsmBlock where
  target : String
  template : String
  constraints : String
  clobbers : List String
  decl : AsmEffects
  deriving Repr, DecidableEq

/-- The single effect contributed by a term. -/
def AsmEffect.effect : AsmEffect → Effects Nat
  | .reads ms => { reads := ms.map Fin.val }
  | .writes ms => { writes := ms.map Fin.val }
  | .allocates ms => { allocates := ms.map Fin.val }
  | .mayUB => { mayUB := true }
  | .mayPoison => { mayPoison := true }
  | .observable => { observable := true }

/-- The declaration used by summaries and the world. The conservative
declaration has every non-control effect. -/
def AsmEffects.effects : AsmEffects → Effects Nat
  | .all => Effects.all.callerView
  | .explicit terms => Effects.joinAll (terms.map AsmEffect.effect)

/-- Memory numbers explicitly named by effects are checked against the data layout. -/
def AsmEffect.memories : AsmEffect → List Nat
  | .reads (.these ms) | .writes (.these ms) | .allocates (.these ms) => ms.map Fin.val
  | _ => []

def AsmEffects.memories : AsmEffects → List Nat
  | .all => []
  | .explicit terms => terms.flatMap AsmEffect.memories

def AsmEffect.memoryArgs : MemSet AsmMemory → List Attr
  | .every => [.word "all"]
  | .these ms => ms.map fun m => .int (.ofNat m.val)

def AsmCodec.readMemory : Attr → Option AsmMemory
  | .int (.ofNat n) => if h : n < maxMemory + 1 then some ⟨n, h⟩ else none
  | _ => none

def AsmCodec.readMemories (args : List Attr) : Option (MemSet AsmMemory) :=
  match args with
  | [.word "all"] => some .every
  | _ => .these <$> args.mapM AsmCodec.readMemory

def AsmEffect.attr : AsmEffect → Attr
  | .reads ms => .app "reads" (AsmEffect.memoryArgs ms)
  | .writes ms => .app "writes" (AsmEffect.memoryArgs ms)
  | .allocates ms => .app "allocates" (AsmEffect.memoryArgs ms)
  | .mayUB => .word "may_ub"
  | .mayPoison => .word "may_poison"
  | .observable => .word "observable"

def AsmEffect.read : Attr → Option AsmEffect
  | .app "reads" args => .reads <$> AsmCodec.readMemories args
  | .app "writes" args => .writes <$> AsmCodec.readMemories args
  | .app "allocates" args => .allocates <$> AsmCodec.readMemories args
  | .word "may_ub" => some .mayUB
  | .word "may_poison" => some .mayPoison
  | .word "observable" => some .observable
  | _ => none

def AsmEffects.attr : AsmEffects → Attr
  | .all => .app "effects" [.word "all"]
  | .explicit terms => .app "effects" (terms.map AsmEffect.attr)

def AsmEffects.read : Attr → Option AsmEffects
  | .app "effects" [.word "all"] => some .all
  | .app "effects" terms => .explicit <$> terms.mapM AsmEffect.read
  | _ => none

/-- The five generic attributes of an assembly operation. -/
def AsmBlock.attrs (b : AsmBlock) : List Attr :=
  [.str b.target, .str b.template, .str b.constraints,
   .app "clobbers" (b.clobbers.map .str), b.decl.attr]

theorem AsmCodec.writableMap {α : Type} (f : α → Attr) (h : ∀ a, (f a).Writable) :
    ∀ (as : List α), Attr.AllWritable (as.map f)
  | [] => trivial
  | a :: as => ⟨h a, AsmCodec.writableMap f h as⟩

theorem AsmCodec.memoryArgs_writable (ms : MemSet AsmMemory) : Attr.AllWritable (AsmEffect.memoryArgs ms) := by
  cases ms with
  | every => exact ⟨show isWord "all" by decide, trivial⟩
  | these ms => exact AsmCodec.writableMap (fun m : AsmMemory => .int (.ofNat m.val)) (fun _ => trivial) ms

theorem AsmEffect.attr_writable (e : AsmEffect) : e.attr.Writable := by
  cases e with
  | reads ms | writes ms | allocates ms => exact ⟨by decide, AsmCodec.memoryArgs_writable ms⟩
  | _ => simp only [attr, Attr.Writable]; decide

theorem AsmEffects.attr_writable (es : AsmEffects) : es.attr.Writable := by
  cases es with
  | all => exact ⟨by decide, ⟨show isWord "all" by decide, trivial⟩⟩
  | explicit terms => exact ⟨by decide, AsmCodec.writableMap _ AsmEffect.attr_writable terms⟩

theorem AsmBlock.attrs_writable (b : AsmBlock) : Attr.AllWritable b.attrs :=
  ⟨trivial, trivial, trivial, ⟨by decide, AsmCodec.writableMap Attr.str (fun _ => trivial) b.clobbers⟩,
    b.decl.attr_writable, trivial⟩

def AsmCodec.readString : Attr → Option String
  | .str s => some s
  | _ => none

/-- Decode only the shape of the block. The validator compares the target
with the enclosing table and looks up the explicitly named memories. -/
def AsmBlock.read : List Attr → Option AsmBlock
  | [.str t, .str s, .str c, .app "clobbers" cs, e] => do
    let clobbers ← cs.mapM AsmCodec.readString
    let decl ← AsmEffects.read e
    pure ⟨t, s, c, clobbers, decl⟩
  | _ => none

theorem AsmCodec.mapM_read_map {α β : Type} (write : α → β) (read : β → Option α)
    (roundtrip : ∀ a, read (write a) = some a) (xs : List α) :
    (xs.map write).mapM read = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, roundtrip, ih]

theorem AsmCodec.readMemory_int (m : AsmMemory) :
    AsmCodec.readMemory (.int (.ofNat m.val)) = some m := by
  simp [AsmCodec.readMemory, m.isLt]

theorem AsmCodec.readMemories_args (ms : MemSet AsmMemory) :
    AsmCodec.readMemories (AsmEffect.memoryArgs ms) = some ms := by
  cases ms with
  | every => rfl
  | these xs =>
    have h := AsmCodec.mapM_read_map (fun m : AsmMemory => Attr.int (.ofNat m.val))
      AsmCodec.readMemory AsmCodec.readMemory_int xs
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs <;> simpa [AsmEffect.memoryArgs, AsmCodec.readMemories, List.mapM_cons, AsmCodec.readMemory_int] using
        congrArg (Option.map MemSet.these) h

@[simp] theorem AsmEffect.read_attr (e : AsmEffect) : read e.attr = some e := by
  cases e <;> simp [attr, read, AsmCodec.readMemories_args]

@[simp] theorem AsmEffects.read_attr (es : AsmEffects) : read es.attr = some es := by
  cases es with
  | all => rfl
  | explicit terms =>
    have h := AsmCodec.mapM_read_map AsmEffect.attr AsmEffect.read AsmEffect.read_attr terms
    cases terms with
    | nil => rfl
    | cons t ts =>
      cases t <;> cases ts <;>
        first | solve | simp [attr, read, AsmEffect.attr, AsmEffect.read, AsmCodec.readMemories_args, List.mapM_cons]
                      | simpa [attr, read, AsmEffect.attr, AsmEffect.read, AsmCodec.readMemories_args, List.mapM_cons]
                          using congrArg (Option.map AsmEffects.explicit) h

/-- Printing and decoding preserve the block, including opaque strings,
empty clobber lists and every explicitly listed effect. -/
@[simp] theorem AsmBlock.read_attrs (b : AsmBlock) : read b.attrs = some b := by
  have hc := AsmCodec.mapM_read_map Attr.str AsmCodec.readString (fun _ => rfl) b.clobbers
  simp [attrs, read, hc]

theorem AsmCodec.map_of_read {α β : Type} (write : α → β) (read : β → Option α)
    (accepted : ∀ {a b}, read b = some a → write a = b) {ys : List β} {xs : List α}
    (h : ys.mapM read = some xs) : xs.map write = ys := by
  induction ys generalizing xs with
  | nil => cases h; rfl
  | cons y ys ih =>
    cases hy : read y with
    | none => simp [List.mapM_cons, hy] at h
    | some a =>
      cases ht : ys.mapM read with
      | none => simp [List.mapM_cons, hy, ht] at h
      | some as =>
        simp [List.mapM_cons, hy, ht] at h
        subst xs
        simp [accepted hy, ih ht]

theorem AsmCodec.memory_of_read {a : Attr} {m : AsmMemory}
    (h : AsmCodec.readMemory a = some m) : Attr.int (.ofNat m.val) = a := by
  unfold AsmCodec.readMemory at h
  split at h
  · split at h <;> cases h
    rfl
  · cases h

theorem AsmCodec.memories_of_read {as : List Attr} {ms : MemSet AsmMemory}
    (h : AsmCodec.readMemories as = some ms) : AsmEffect.memoryArgs ms = as := by
  unfold AsmCodec.readMemories at h
  split at h
  · cases h
    rfl
  · obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact AsmCodec.map_of_read _ _ AsmCodec.memory_of_read hx

theorem AsmCodec.effect_of_read {a : Attr} {e : AsmEffect}
    (h : AsmEffect.read a = some e) : e.attr = a := by
  unfold AsmEffect.read at h
  split at h
  all_goals first
    | obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [AsmEffect.attr, AsmCodec.memories_of_read hms]
    | cases h <;> rfl

theorem AsmCodec.effects_of_read {a : Attr} {es : AsmEffects}
    (h : AsmEffects.read a = some es) : es.attr = a := by
  unfold AsmEffects.read at h
  split at h
  · cases h
    rfl
  · obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [AsmEffects.attr, AsmCodec.map_of_read _ _ AsmCodec.effect_of_read hx]
  · cases h

/-- Every accepted attribute list is the encoding of the decoded block. -/
theorem AsmBlock.attrs_of_read {as : List Attr} {b : AsmBlock}
    (h : read as = some b) : b.attrs = as := by
  unfold read at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨cs, hc, es, he, hb⟩ := h
    cases hb
    have hs : ∀ {a s}, AsmCodec.readString a = some s → Attr.str s = a := by
      intro a s hs
      cases a <;> cases hs
      rfl
    simp [attrs, AsmCodec.effects_of_read he, AsmCodec.map_of_read _ _ hs hc]
  · cases h

end Koan.Core
