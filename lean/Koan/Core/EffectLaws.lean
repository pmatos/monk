import Koan.Core.AllocaLaws
import Koan.Core.LoadLaws
import Koan.Core.StorePtrLaws
import Koan.Core.StoreFloatLaws
import Koan.Core.MemCopyPoison
import Koan.Core.MemSetPoison
import Koan.Core.FieldAddrLaws
import Koan.Core.PtrIntLaws
import Koan.Core.GlobalAddrLaws
import Koan.Core.FuncAddrLaws
import Koan.Execution.MemoryObligationLaws
import Koan.Core.ScalarEffectLaws
import Koan.Core.AsmReadLaws
import Koan.Core.AsmMemoryLaws

/-!
# The core dialect's effect obligations

The core dialect's effect declarations are sound: it is lawful in its
effects. Each effect that a core op leaves out, it does not have:

* _No may-UB._ Every core op but the four divisions, `cond_br`,
  `unreachable`, the loads and stores of an integer, a pointer or a
  float, `memCopy`, `memSet` and `ptrExpose` never ends in UB. Each rule that gives a result gives it at once, `freeze`, the
  float arithmetic and the conversions from integers and between formats
  after choosing bits, and `br` and `ret` go to their successor or return.
* _No may produce poison._ On operands with no poison, every op that does
  not declare it gives a defined result: `add`, `sub` and `mul` without
  flags, the divisions without `exact` when they give a result, the bitwise
  ops, `icmp`, `select`, the width changes, `const` at an integer
  and at a float type, `freeze`, `fcmp` and the float arithmetic without
  `nnan` and `ninf`, whose NaN results are defined bits, the bit casts,
  the conversions from integers, the conversions between formats, the
  pointer offset, the field address, and `ptrExpose` and `ptrFromInt`.
  A store gives no result, so none is poison.
* _No control._ Every core op that does not declare control is not a
  terminator.
* _No write, read or allocation._ Every core op but `alloca`, the loads
  and stores, `memCopy`, `memSet`, `ptrExpose` and `ptrFromInt` touches
  no memory. Each but `fieldAddr`, `globalAddr` and `funcAddr` runs with memory by its
  rule in the set monad and keeps the memories, at every layout and naming
  of them (the section on the core's rules with memory); `fieldAddr`, `globalAddr`
  and `funcAddr` give their results at once and keep them, by their own
  rules (the sections on the field address and global address
  obligations). `alloca` writes and reads
  no memory, and allocates only in the memory it declares, by its own rule
  (the section on the stack allocation obligations). A load, `load`,
  `loadPtr` or `loadFloat`, writes no memory, allocates in none, and reads
  only the memory it declares, by its own rule (the sections on the load,
  pointer load and float load obligations). A store, `store`, `storePtr`
  or `storeFloat`, writes only the memory it declares, reads none, its own
  included, and allocates in none, by its own rule (the sections on the
  store, pointer store and float store obligations). `memCopy` writes and
  reads only the memory it declares, and allocates in none, by its own
  rule (the section on the copy and move obligations), and `memSet` writes
  only the memory it declares, as a store does (the section on the fill
  obligations). `ptrExpose` and `ptrFromInt` write no memory, allocate in
  none, and read only the memory they declare (the section on pointers as
  integers obligations).

So each op but `alloca`, the loads and stores, `fieldAddr`, `globalAddr`, `funcAddr`,
`memCopy`, `memSet`, `ptrExpose` and `ptrFromInt` is tied, and the first two obligations, stated over the semantics with
memory, follow from what its rule does in the set monad; `alloca`,
`fieldAddr`, `globalAddr` and `funcAddr` meet them by their rules with memory, a load declares both
may-UB and may produce poison, so neither asks anything of it, and a
store, `memCopy` and `memSet` declare may-UB and make no poison, since
they give no result.

`call` has no rule of its own, so the obligations leave it out: its meaning
is its callee's run, and its effects are its callee's
(ADR-2026-10-29-2006).

The obligations have teeth: the next section declares the core ops' effects
with `sdiv` left without may-UB, and shows that the obligations reject that
declaration, as the section on semantics that the obligations reject shows
for semantics. The sections on a load declared without a read and on a
store declared without a write do the same for a `load` that leaves out the
read of its memory and a `store` that leaves out the write.
-/

namespace Koan

/-- The core dialect is lawful in its effects: every effect that a core op
leaves out, it does not have. Each op that touches no memory and reads no
item of the run runs with memory by its rule in the set monad
(`Core.Op.liftsSetM`), so each of its obligations follows from its own rule
there; `alloca`, the loads and stores, `fieldAddr`, `globalAddr`, `funcAddr`, `memCopy` and `memSet` meet each
by their own rules with memory. -/
theorem Core.lawfulDialectEffects : LawfulDialectEffects CoreDialect where
  neverUB op _ _ h := Core.Op.memCases (P := fun op =>
      (Koan.effects (d := CoreDialect) op).mayUB = false → NeverUB (d := CoreDialect) op) op
    (fun op hm hi h => NeverUB.ofLifts (Core.Op.liftsSetM op hm hi) (Core.Op.neverUB_all op h))
    (fun k t c a n _ => Core.alloca_neverUB k t c a n) (fun _ _ _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    (fun s j n w _ => Core.fieldAddr_neverUB s j n w) (fun s n _ => Core.globalAddr_neverUB s n)
    (fun s n _ => Core.funcAddr_neverUB s n)
    (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun n w _ => Core.ptrFromInt_neverUB n w) Core.asm_neverUB h
  makesNoPoison op _ _ h := Core.Op.memCases (P := fun op =>
      (Koan.effects (d := CoreDialect) op).mayPoison = false → MakesNoPoison (d := CoreDialect) op) op
    (fun op hm hi h => MakesNoPoison.ofLifts (Core.Op.liftsSetM op hm hi)
      (Core.Op.makesNoPoison_all op h))
    (fun k t c a n _ => Core.alloca_makesNoPoison k t c a n) (fun _ _ _ _ h => nomatch h)
    (fun o w a n _ => Core.store_makesNoPoison o w a n) (fun _ _ _ _ h => nomatch h)
    (fun o mp a n _ => Core.storePtr_makesNoPoison o mp a n) (fun _ _ _ _ _ h => nomatch h)
    (fun o e m a n _ => Core.storeFloat_makesNoPoison o e m a n)
    (fun s j n w _ => Core.fieldAddr_makesNoPoison s j n w)
    (fun s n _ => Core.globalAddr_makesNoPoison s n)
    (fun s n _ => Core.funcAddr_makesNoPoison s n)
    (fun k o w n _ => Core.memCopy_makesNoPoison k o w n)
    (fun o v w n _ => Core.memSet_makesNoPoison o v w n)
    (fun n w _ => Core.ptrExpose_makesNoPoison n w) (fun n w _ => Core.ptrFromInt_makesNoPoison n w) Core.asm_makesNoPoison h
  notControl := Core.Op.notControl_all
  writesNot op _ _ _ _ lay ρ L x hx := Core.Op.memCases (P := fun op =>
      ¬ ((Koan.effects (d := CoreDialect) op).writes.map ρ).Has x →
        OwnRuleHas lay ρ L (WritesNot x) (d := CoreDialect) op) op
    (fun op hm hi _ => OwnRuleHas.ofLifts (Core.Op.liftsSetM op hm hi) lay ρ L fun c =>
        writesNot_lift x c)
    (fun k t c a n _ => Core.alloca_writesNot k t c a n lay ρ L x)
    (fun o w a n _ => Core.load_writesNot o w a n lay ρ L x)
    (fun o w a n hx => Core.store_writesNot o w a n lay ρ L x hx)
    (fun o mp a n _ => Core.loadPtr_writesNot o mp a n lay ρ L x)
    (fun o mp a n hx => Core.storePtr_writesNot o mp a n lay ρ L x hx)
    (fun o e m a n _ => Core.loadFloat_writesNot o e m a n lay ρ L x)
    (fun o e m a n hx => Core.storeFloat_writesNot o e m a n lay ρ L x hx)
    (fun s j n w _ => Core.fieldAddr_writesNot s j n w lay ρ L x)
    (fun s n _ => Core.globalAddr_writesNot s n lay ρ L x)
    (fun s n _ => Core.funcAddr_writesNot s n lay ρ L x)
    (fun k o w n hx => Core.memCopy_writesNot k o w n lay ρ L x hx)
    (fun o v w n hx => Core.memSet_writesNot o v w n lay ρ L x hx)
    (fun n w _ => Core.ptrExpose_writesNot n w lay ρ L x)
    (fun n w _ => Core.ptrFromInt_writesNot n w lay ρ L x)
    (fun b ts rs => Core.asm_writesNot b ts rs lay ρ L x) hx
  readsNot op _ _ _ _ lay ρ L x hx := Core.Op.memCases (P := fun op =>
      ¬ ((Koan.effects (d := CoreDialect) op).reads.map ρ).Has x →
        OwnRuleHas lay ρ L (ReadsNot x) (d := CoreDialect) op) op
    (fun op hm hi _ => OwnRuleHas.ofLifts (Core.Op.liftsSetM op hm hi) lay ρ L fun c =>
        readsNot_lift x c)
    (fun k t c a n _ => Core.alloca_readsNot k t c a n lay ρ L x)
    (fun o w a n hx => Core.load_readsNot o w a n lay ρ L x hx)
    (fun o w a n _ => Core.store_readsNot o w a n lay ρ L x)
    (fun o mp a n hx => Core.loadPtr_readsNot o mp a n lay ρ L x hx)
    (fun o mp a n _ => Core.storePtr_readsNot o mp a n lay ρ L x)
    (fun o e m a n hx => Core.loadFloat_readsNot o e m a n lay ρ L x hx)
    (fun o e m a n _ => Core.storeFloat_readsNot o e m a n lay ρ L x)
    (fun s j n w _ => Core.fieldAddr_readsNot s j n w lay ρ L x)
    (fun s n _ => Core.globalAddr_readsNot s n lay ρ L x)
    (fun s n _ => Core.funcAddr_readsNot s n lay ρ L x)
    (fun k o w n hx => Core.memCopy_readsNot k o w n lay ρ L x hx)
    (fun o v w n _ => Core.memSet_readsNot o v w n lay ρ L x)
    (fun n w hx => Core.ptrExpose_readsNot n w lay ρ L x hx)
    (fun n w hx => Core.ptrFromInt_readsNot n w lay ρ L x hx)
    (fun b ts rs => Core.asm_readsNot b ts rs lay ρ L x) hx
  allocatesNot op _ _ _ _ lay ρ L x hx := Core.Op.memCases (P := fun op =>
      ¬ ((Koan.effects (d := CoreDialect) op).allocates.map ρ).Has x →
        OwnRuleHas lay ρ L (AllocatesNot x) (d := CoreDialect) op) op
    (fun op hm hi _ => OwnRuleHas.ofLifts (Core.Op.liftsSetM op hm hi) lay ρ L fun c =>
        allocatesNot_lift x c)
    (fun k t c a n hx => Core.alloca_allocatesNot k t c a n lay ρ L x hx)
    (fun o w a n _ => Core.load_allocatesNot o w a n lay ρ L x)
    (fun o w a n _ => Core.store_allocatesNot o w a n lay ρ L x)
    (fun o mp a n _ => Core.loadPtr_allocatesNot o mp a n lay ρ L x)
    (fun o mp a n _ => Core.storePtr_allocatesNot o mp a n lay ρ L x)
    (fun o e m a n _ => Core.loadFloat_allocatesNot o e m a n lay ρ L x)
    (fun o e m a n _ => Core.storeFloat_allocatesNot o e m a n lay ρ L x)
    (fun s j n w _ => Core.fieldAddr_allocatesNot s j n w lay ρ L x)
    (fun s n _ => Core.globalAddr_allocatesNot s n lay ρ L x)
    (fun s n _ => Core.funcAddr_allocatesNot s n lay ρ L x)
    (fun k o w n _ => Core.memCopy_allocatesNot k o w n lay ρ L x)
    (fun o v w n _ => Core.memSet_allocatesNot o v w n lay ρ L x)
    (fun n w _ => Core.ptrExpose_allocatesNot n w lay ρ L x)
    (fun n w _ => Core.ptrFromInt_allocatesNot n w lay ρ L x)
    (fun b ts rs => Core.asm_allocatesNot b ts rs lay ρ L x) hx

instance : LawfulDialectEffects CoreDialect := Core.lawfulDialectEffects

end Koan
