import Lines.LocK
import Tammes.LocParts
import L15.LocData

/-! # The three kernel checks of the local certificate for 15 lines

The first check runs over the 42 edges; it is evaluated in 3 parts of 14 edges. -/

namespace L15
open Tammes.Loc.K Lines.LocK
theorem part0 : LocData.inst.part 0 14 = true := by decide +kernel
theorem part1 : LocData.inst.part 14 14 = true := by decide +kernel
theorem part2 : LocData.inst.part 28 14 = true := by decide +kernel
theorem loc1 : LocData.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step (k := 14) part0 (Inst.rest_step (k := 14) part1 (Inst.rest_step (k := 14) part2 (by decide +kernel))))
theorem loc2 : ok2 15 LocData.inst LocData.acute = true := by decide +kernel
theorem loc3 : ok3 15 LocData.inst LocData.acute = true := by decide +kernel
end L15
