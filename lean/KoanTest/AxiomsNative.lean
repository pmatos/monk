import KoanTest.AxiomsCtorIdx

/-!
Tests that `#check_axioms` allows native evaluation only in `KoanTest`
(ADR-2026-10-30-1452). The human ruled on 2026-12-05 that the spec, `Koan`,
and what `koan-ref` runs, `KoanRef`, trust no native evaluation, while the
tests may (docs/proof-trust.md). Each test declares its code inside a command
that reports what the check finds and then drops the code, so nothing here
reaches the check of `KoanCheck`.
-/

namespace KoanTest

open Lean Elab Command

/-- `#untrusted_outside_tests_in (cmds) n₁ n₂ …` is `#untrusted_in`, but
checks each `nᵢ` as the check checks a declaration of `Koan` or `KoanRef`,
where native evaluation is not allowed. -/
syntax (name := untrustedOutsideTestsIn)
  "#untrusted_outside_tests_in " "(" command* ")" ident+ : command

@[command_elab untrustedOutsideTestsIn]
def elabUntrustedOutsideTestsIn : CommandElab
  | `(#untrusted_outside_tests_in ( $cmds* ) $ns*) => withoutModifyingEnv do
    for c in cmds do elabCommand c
    let env ← getEnv
    let natives ← IO.mkRef ({} : NameSet)
    let mut lines := #[]
    for n in ns do
      let n := n.getId
      let some info := env.find? n | throwError "{n} is not declared"
      let why ← untrusted env natives false n info
      lines := lines.push s!"{n}: {why.getD "trusted"}"
    logInfo ("\n".intercalate lines.toList)
  | _ => throwUnsupportedSyntax

end KoanTest

-- In a test, a proof by native evaluation is trusted.
/-- info: NativeTest.big: trusted -/
#guard_msgs in
#untrusted_in (
  theorem NativeTest.big : 2 ^ 70 % 7 = 2 := by native_decide
) NativeTest.big

-- In the spec or in `koan-ref`'s code, the same proof is not.
/-- info: NativeTest.big: depends on the axioms [NativeTest.big._native.native_decide.ax_1_1] -/
#guard_msgs in
#untrusted_outside_tests_in (
  theorem NativeTest.big : 2 ^ 70 % 7 = 2 := by native_decide
) NativeTest.big

-- A proof by the kernel's own evaluation stays trusted there.
/-- info: NativeTest.big: trusted -/
#guard_msgs in
#untrusted_outside_tests_in (
  theorem NativeTest.big : 2 ^ 70 % 7 = 2 := by decide +kernel
) NativeTest.big
