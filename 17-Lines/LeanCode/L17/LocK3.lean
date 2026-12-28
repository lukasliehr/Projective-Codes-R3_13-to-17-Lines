import Lines.LocK
import Tammes.LocParts
import L17.LocData3

/-! # The three kernel checks of the local certificate for 17 lines (triangulation 3)

The first check runs over the 48 edges; it is evaluated in 4 parts of 12 edges. -/

namespace L17.V3
open Tammes.Loc.K Lines.LocK
theorem part0 : LocData3.inst.part 0 12 = true := by decide +kernel
theorem part1 : LocData3.inst.part 12 12 = true := by decide +kernel
theorem part2 : LocData3.inst.part 24 12 = true := by decide +kernel
theorem part3 : LocData3.inst.part 36 12 = true := by decide +kernel
theorem loc1 : LocData3.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step (k := 12) part0 (Inst.rest_step (k := 12) part1 (Inst.rest_step (k := 12) part2 (Inst.rest_step (k := 12) part3 (by decide +kernel)))))
theorem loc2 : ok2 17 LocData3.inst LocData3.acute = true := by decide +kernel
theorem loc3 : ok3 17 LocData3.inst LocData3.acute = true := by decide +kernel
end L17.V3
