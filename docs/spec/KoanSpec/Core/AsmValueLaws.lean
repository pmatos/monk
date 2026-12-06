import VersoManual
import Koan.Core.AsmValueLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly faults and poison results" =>

:::moduleDocs (fingerprint := "14782508088403140058")
:::

:::readable Koan.Core.traceAsm_ub_effect (fingerprint := "16506111730653303999")
Every genuine assembly fault comes from a permitted UB answer. An operation that omits the UB effect therefore cannot fault in its memory semantics.
:::

:::readable Koan.Core.asmGuard_true Koan.Core.finishAsm_values Koan.Core.traceAsm_values (fingerprint := "16264530522428652333")
Admission of a returning response checks the poison policy together with the result types. A poison operand propagates to all results. From defined operands, a poison result requires the declared poison effect.
:::

:::readable Koan.Core.asmPoisoned_iff Koan.Core.asmAnyPoison_iff (fingerprint := "7599261123646768900")
The executable list check is equivalent to poison in the corresponding typed vector. An instruction with no poison effect therefore produces defined results on defined inputs.
:::

:::readable Koan.Core.asm_neverUB Koan.Core.asm_makesNoPoison (fingerprint := "17233646960251489735")
Every genuine assembly fault comes from a permitted UB answer, so a block whose declared effects omit may-UB cannot fault in its memory semantics, and one that omits may-poison makes no poison on defined operands.
:::
