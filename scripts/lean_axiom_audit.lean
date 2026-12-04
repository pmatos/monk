import KoanTest

/-!
A read-only audit of the axioms that the declarations of `lean/` rest on
(docs/proof-trust.md). It changes nothing and is not part of any build or
hook: `#check_axioms` in `lean/KoanCheck.lean` is the check that CI runs.
This script only counts, so that a person can see the whole picture at once.

Run it from `lean/` after `lake build`:

    lake env lean ../scripts/lean_axiom_audit.lean

It prints, for each library (`Koan`, `KoanRef`, `KoanTest`):

* how many user-written theorems and definitions it has, where "user-written"
  means a declaration with a source range that is not a compiler or
  equation-compiler detail;
* how many of them rest on no axiom, on `propext`/`Quot.sound` only, on
  `Classical.choice` too, on an axiom of native evaluation, on `sorryAx`,
  on `Lean.ofReduceBool` or `Lean.trustCompiler`, or on any other axiom;
* every declaration in the last four groups, with its module;
* every declaration that is `unsafe`, `partial`, `implemented_by`, `extern`
  or `@[csimp]`, and every `opaque` constant and every `axiom`.
-/

open Lean Elab Command

namespace ProofTrustAudit

def roots : List Name := [`Koan, `KoanRef, `KoanTest]

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- An axiom that native evaluation added: its name has a `_native`
component followed by the tactic and an `ax_…` part. -/
def isNativeName (n : Name) : Bool :=
  match n.components.reverse with
  | .str _ ax :: _ :: native :: _ => ax.startsWith "ax_" && native == `_native
  | _ => false

inductive Bucket where
  | none | basic | choice | native | sorry | reduceBool | other
  deriving BEq, Repr, Inhabited

def Bucket.label : Bucket → String
  | .none => "no axioms"
  | .basic => "propext / Quot.sound only"
  | .choice => "+ Classical.choice"
  | .native => "+ native-evaluation axiom (bv_decide / native_decide)"
  | .sorry => "sorryAx"
  | .reduceBool => "Lean.ofReduceBool / Lean.trustCompiler"
  | .other => "other (custom) axiom"

def Bucket.all : List Bucket := [.none, .basic, .choice, .native, .sorry, .reduceBool, .other]

def bucketOf (axs : Array Name) : Bucket := Id.run do
  if axs.contains ``sorryAx then return .sorry
  if axs.any (fun a => a == `Lean.ofReduceBool || a == `Lean.trustCompiler) then
    return .reduceBool
  if axs.any (fun a => !standard.contains a && !isNativeName a) then return .other
  if axs.any isNativeName then return .native
  if axs.contains ``Classical.choice then return .choice
  if axs.isEmpty then return .none
  return .basic

structure Row where
  lib : Name
  mod : Name
  name : Name
  isTheorem : Bool
  bucket : Bucket
  axs : Array Name

/-- A declaration that a person wrote: it has a source range and its name is
not one of the details that Lean generates (`match_1`, `eq_1`, `_proof_1`,
…). -/
def userWritten (n : Name) : CommandElabM Bool := do
  if n.isInternalDetail then return false
  if let .str _ s := n then
    if s.startsWith "eq_" || s == "eq_def" || s.startsWith "match_" ||
       s == "ctorIdx" || s == "_impl" then return false
  return (← findDeclarationRanges? n).isSome

def run : CommandElabM Unit := do
  let env ← getEnv
  let mut rows : Array Row := #[]
  let mut flags : Array String := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    let lib := mod.getRoot
    unless roots.contains lib do continue
    for n in env.header.moduleData[i]!.constNames do
      let some info := env.find? n | continue
      -- Flags, over every declaration, generated ones included.
      if info.isUnsafe then flags := flags.push s!"unsafe\t{n}\t{mod}"
      if info matches .opaqueInfo _ then
        let why := if env.contains (n.str "_unsafe_rec") then "partial" else "opaque"
        flags := flags.push s!"{why}\t{n}\t{mod}"
      if info matches .axiomInfo _ then flags := flags.push s!"axiom\t{n}\t{mod}"
      if let some impl := Compiler.getImplementedBy? env n then
        flags := flags.push s!"implemented_by {impl}\t{n}\t{mod}"
      if isExtern env n then flags := flags.push s!"extern\t{n}\t{mod}"
      if Compiler.hasCSimpAttribute env n then flags := flags.push s!"csimp\t{n}\t{mod}"
      let isTheorem := info.isTheorem
      let isDef := info matches .defnInfo _
      unless isTheorem || isDef do continue
      unless ← userWritten n do continue
      let axs ← liftCoreM (collectAxioms n)
      rows := rows.push { lib, mod, name := n, isTheorem, bucket := bucketOf axs, axs }
  IO.println "# Axiom audit of lean/ (user-written declarations)\n"
  for lib in roots do
    let mine := rows.filter (·.lib == lib)
    let theorems := mine.filter (·.isTheorem)
    let defs := mine.filter (!·.isTheorem)
    IO.println s!"## {lib}: {theorems.size} theorems, {defs.size} definitions"
    for b in Bucket.all do
      let t := (theorems.filter (·.bucket == b)).size
      let d := (defs.filter (·.bucket == b)).size
      if t + d > 0 then IO.println s!"  {b.label}: {t} theorems, {d} definitions"
  IO.println "\n## Declarations that rest on more than the standard axioms"
  for r in rows do
    if r.bucket == .native || r.bucket == .sorry || r.bucket == .reduceBool ||
       r.bucket == .other then
      let extra := r.axs.filter (!standard.contains ·)
      IO.println s!"{r.bucket.label}\t{r.name}\t{r.mod}\t{extra.toList}"
  IO.println "\n## Flagged declarations (generated ones included)"
  -- Lean's own `T.ctorIdx` / `T.ctorIdx._impl` pair, exempt by the ruling in
  -- pmatos/funk#511, is counted apart and not listed.
  let isCtorIdx (f : String) := (f.splitOn ".ctorIdx").length > 1
  let kinds := flags.map (fun f =>
    let k := ((f.splitOn "\t").head!.splitOn " ").head!
    if isCtorIdx f then k ++ " (Lean's ctorIdx pair)" else k) |>.toList
  let kindNames := kinds.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) []
  for k in kindNames do
    IO.println s!"  {k}: {(kinds.filter (· == k)).length}"
  for f in flags do
    unless f.startsWith "csimp" || isCtorIdx f do IO.println f
  IO.println s!"\nLean.ofReduceBool exists in this toolchain: {env.contains `Lean.ofReduceBool}"

end ProofTrustAudit

#eval ProofTrustAudit.run
