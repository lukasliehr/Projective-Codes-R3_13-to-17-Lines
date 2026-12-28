import L16.CTab
import L16.CLeft
import L16.GenL
import L16.Main

/-! # 16 lines: the triangulations that the search leaves are excluded, except the best one -/

namespace L16.COut
open Tammes Lines Lines.Pair
theorem codes : GenL.left = CLeft.certs.map fun c => c.M.F := by decide +kernel
/-- **The 187 triangulations `GenL.left` have no realization by 16 lines.** -/
theorem all : ∀ F ∈ GenL.left, SOutL h32 c0 (full h32 (triQ 32 16 F)) := fun F hF => by
  rw [codes] at hF
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF
  exact cert_out h32 c
/-- the same in the form of the main theorem -/
theorem out : ∀ l ∈ GenL.left.map fun F => full h32 (triQ 32 16 F), SOutL h32 c0 l := fun l hl => by
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hl
  exact all F hF
end L16.COut
#print axioms L16.COut.out
