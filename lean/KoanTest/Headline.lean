import Koan
import KoanTest.HeadlinePin

/-!
koan's headline results: the statements that must never drift
(ADR-2026-12-05-0930). The human ruled the list on 2026-12-05. Changing this
file, a pin included, needs the human: a pull request that touches it waits
for them to queue it (ADR-2026-12-05-0931). If a headline result cannot be
proved as stated, stop and open a `human-ready` issue with the goal. This
file holds only its imports and the pins.
-/

#pin_headline
  Koan.Module.WellFormed.parse_print "2305035533"
  Koan.Module.Valid.parse_print "944766511"
  Koan.Module.Valid.print_injective "3060780005"
  Koan.Module.problems_eq_nil_iff "3018583909"
  Koan.Func.valid_iff "171953564"
  Koan.Module.callable_iff_valid "270269611"
  Koan.Gpu.Callback.run_sound "3853806940"
  Koan.Core.lawfulDialectSet "3266119512"
  Koan.Core.lawfulDialectText "3824766220"
  Koan.Core.lawfulDialectTotal "2886151724"
  Koan.Core.ordinary_lawfulMonotone "2617333335"
  Koan.Core.lawfulDialectMemPoison "4189544395"
  Koan.Core.lawfulDialectEffects "4003413568"
  Koan.Core.lawfulDialectAddresses "2369522550"
  Koan.Gpu.lawfulDialectName "2814257760"
  Koan.Gpu.lawfulDialectText "1315969271"
  Koan.Gpu.lawfulTotal "2286791822"
  Koan.Gpu.lawfulMonotone "3809431064"
  Koan.Gpu.lawfulMemPoison "1824438957"
  Koan.Gpu.lawfulDialectEffects "1825303540"
  Koan.Gpu.lawfulAddresses "730852105"
  Koan.Gpu.instLawfulDialectTextSum "2612141280"
  Koan.Gpu.coreGpu_lawfulTotal "3388397980"
  Koan.Gpu.ordinary_lawfulMonotone "2935225690"
  Koan.Gpu.coreGpu_lawfulMemPoison "3381019737"
  Koan.Gpu.coreGpu_lawfulEffects "3069940140"
  Koan.Gpu.coreGpu_lawfulAddresses "2500322682"
