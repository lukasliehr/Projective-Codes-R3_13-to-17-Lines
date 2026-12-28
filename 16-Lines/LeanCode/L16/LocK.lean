import Lines.LocK
import Tammes.LocParts
import L16.LocData

/-! # The three kernel checks of the local certificate for 16 lines

The first check runs over the 45 edges; it is evaluated in 3 parts of 15 edges. -/

namespace L16
open Tammes.Loc.K Lines.LocK
theorem part0 : LocData.inst.part 0 15 = true := by decide +kernel
theorem part1 : LocData.inst.part 15 15 = true := by decide +kernel
theorem part2 : LocData.inst.part 30 15 = true := by decide +kernel
theorem loc1 : LocData.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step (k := 15) part0 (Inst.rest_step (k := 15) part1 (Inst.rest_step (k := 15) part2 (by decide +kernel))))
theorem loc2 : ok2 16 LocData.inst LocData.acute = true := by decide +kernel
theorem loc3 : ok3 16 LocData.inst LocData.acute = true := by decide +kernel
end L16
