import VersoManual
import Koan.Core.AsmProgress
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Returning assembly executions" =>

:::moduleDocs (fingerprint := "7481351820220220972")
:::

:::readable Koan.Core.asmWitness Koan.Core.asmWitnesses Koan.Core.asmKeyWitness (fingerprint := "8942811984338713088")
For every result type the witness chooses zero bits or a pointer without provenance when the operands are defined. A poison operand makes the witness choose poison for each result.
:::

:::readable Koan.Core.asmWitnesses_resolve Koan.Core.asmWitnesses_pointers Koan.Core.asmWitnesses_reply Koan.Core.asmWitnesses_all Koan.Core.asmWitnesses_clean (fingerprint := "7126008162615559142")
Resolving the witness produces the expected typed values under every handle assignment. Its pointers have no provenance, so no allocation or prior escape is necessary.
:::

:::readable Koan.Core.finishAsm_witness Koan.Core.AsmOracle.constant Koan.Core.AsmOracle.witness Koan.Core.traceAsm_witness (fingerprint := "7050523374635587172")
The selections form one fixed world for every operand vector and result signature. An observable step can receive the corresponding ordered response. Both forms return, even when the program evaluates distinct blocks or runs multiple calls.
:::

:::readable Koan.Core.asmMemoryStep_returns Koan.Core.asmPoisoned_all Koan.Core.asmMemoryStep_ub_iff (fingerprint := "14973664552244707915")
Every assembly instruction has an outcome from each starting memory and returns on a defined input. Its declared effects govern which steps can fault. The poison guarantee applies to every admissible response, including responses of worlds other than the witness.
:::

:::readable Koan.Core.asm_memTotal Koan.Core.asm_memReturnsOnDefined Koan.Core.asm_memPropagates (fingerprint := "7912675677237382713")
Every assembly instruction has an outcome from each starting memory and returns on a defined input. On a poison operand every admissible answer, including those of worlds other than the witness, has only poison results.
:::
