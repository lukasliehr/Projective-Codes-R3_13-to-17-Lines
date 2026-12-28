import Lines.LocK
import Tammes.LocParts
import L13.LocData

/-! # The three kernel checks of the local certificate for 13 lines

The first check runs over the 36 edges; it is evaluated in 3 parts of 12 edges. -/

namespace L13
open Tammes.Loc.K Lines.LocK
theorem part0 : LocData.inst.part 0 12 = true := by decide +kernel
theorem part1 : LocData.inst.part 12 12 = true := by decide +kernel
theorem part2 : LocData.inst.part 24 12 = true := by decide +kernel
theorem loc1 : LocData.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step (k := 12) part0 (Inst.rest_step (k := 12) part1 (Inst.rest_step (k := 12) part2 (by decide +kernel))))
theorem loc2 : ok2 13 LocData.inst LocData.acute = true := by decide +kernel
theorem loc3 : ok3 13 LocData.inst LocData.acute = true := by decide +kernel
end L13
