import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
The command that pins koan's headline results (ADR-2026-12-05-0930). The
human ruled on 2026-12-05 that the statements of a short list of theorems,
the headline results, change only by their hand: `KoanTest/Headline.lean`
lists them, and a pull request that touches that file waits for the human to
queue it (ADR-2026-12-05-0931).

`#pin_headline n₁ "p₁" n₂ "p₂" …` fails the build when a declaration `nᵢ`
does not exist, when the pin of its statement is not `pᵢ`, or when it rests
on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The
pin covers the statement only, the declaration's type, as the human ruled:
a new proof keeps it, and so does a change to a definition that the
statement names. The spec's fingerprints (ADR-2026-11-05-2012) cover those
definitions. The pin is a hash of the type with the names of its bound
variables erased, so renaming a binder keeps it too.
-/

namespace KoanTest

open Lean Elab Command

/-- `e` with every bound variable's name erased and every annotation dropped. -/
def eraseBinderNames : Expr → Expr
  | .forallE _ t b bi => .forallE .anonymous (eraseBinderNames t) (eraseBinderNames b) bi
  | .lam _ t b bi => .lam .anonymous (eraseBinderNames t) (eraseBinderNames b) bi
  | .letE _ t v b nonDep =>
    .letE .anonymous (eraseBinderNames t) (eraseBinderNames v) (eraseBinderNames b) nonDep
  | .app f a => .app (eraseBinderNames f) (eraseBinderNames a)
  | .mdata _ e => eraseBinderNames e
  | .proj s i e => .proj s i (eraseBinderNames e)
  | e => e

/-- The pin of a statement: the hash of the type, its binders' names erased,
in decimal digits. -/
def statementPin (type : Expr) : String :=
  toString (eraseBinderNames type).hash

/-- `#pin_headline n₁ "p₁" n₂ "p₂" …` checks each headline result `nᵢ`
against its pin `pᵢ` and against Lean's three standard axioms. -/
syntax (name := pinHeadline) "#pin_headline " (ident str)+ : command

@[command_elab pinHeadline]
def elabPinHeadline : CommandElab
  | `(#pin_headline $[$ns $ps]*) => do
    let env ← getEnv
    let standard := [``propext, ``Classical.choice, ``Quot.sound]
    let mut problems : Array String := #[]
    for n in ns, p in ps do
      let n := n.getId
      let some info := env.find? n
        | problems := problems.push s!"{n} is not declared"; continue
      let pin := statementPin info.type
      unless pin == p.getString do
        problems := problems.push
          s!"the statement of {n} changed: its pin is now \"{pin}\". Only the human re-pins it."
      let bad := (← liftCoreM (collectAxioms n)).filter (!standard.contains ·)
      unless bad.isEmpty do
        problems := problems.push s!"{n} depends on the axioms {bad.toList}"
    unless problems.isEmpty do
      throwError m!"#pin_headline found {problems.size} problems:\n" ++
        "\n".intercalate problems.toList
  | _ => throwUnsupportedSyntax

end KoanTest
