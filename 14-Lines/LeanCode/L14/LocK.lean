import Lines.LocK
import Tammes.LocParts
import L14.LocData

/-! # The three kernel checks of the local certificate for 14 lines

The first check runs over the 39 edges; it is evaluated in 3 parts of 13 edges. -/

namespace L14
open Tammes.Loc.K Lines.LocK
theorem part0 : LocData.inst.part 0 13 = true := by decide +kernel
theorem part1 : LocData.inst.part 13 13 = true := by decide +kernel
theorem part2 : LocData.inst.part 26 13 = true := by decide +kernel
theorem loc1 : LocData.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step (k := 13) part0 (Inst.rest_step (k := 13) part1 (Inst.rest_step (k := 13) part2 (by decide +kernel))))
theorem loc2 : ok2 14 LocData.inst LocData.acute = true := by decide +kernel
theorem loc3 : ok3 14 LocData.inst LocData.acute = true := by decide +kernel
end L14
