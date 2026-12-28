import L15.CTab
import L15.GenL
import L15.Main
import Lines.CertPairEnd
import L15.CLeft0
import L15.CLeft1
import L15.CLeft2
import L15.CLeft3
import L15.CLeft4
import L15.CLeft5
import L15.CHard3
import L15.CHard8

/-! # 15 lines: the triangulations that the search leaves are excluded, except the best one

3601 triangulations have small certificates in the labels of the search. 2 have large trees in other labels; `ICHard…` are the renumberings (number of the tree, triangulation, renumbering and
its inverse). -/

set_option maxRecDepth 100000
noncomputable section
namespace L15.COut
open Tammes Lines Lines.Pair
noncomputable def ICHard3 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 10180041345550141787524589376046406181104673607401371354864852301089068093892522384036299902739019315208427422266219069508239644755783642656940471898176, 42026190415368710884961119515313665, 46974697593772038081194912442023940)]
noncomputable def ICHard8 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 11612343236896670768383748366580625916272220817146533889334166932177225155606619801996236845223233922257531419264267275228513429520862186801337768890432, 10445925008298191646425518234992645, 42066432126134148797665803741561345)]
/-- the triangulations with large trees -/
noncomputable def hard : List ℕ := ICHard3.map (fun d => d.2.1) ++ ICHard8.map (fun d => d.2.1)
theorem codes : (GenL.left.filter fun F => !(hard.any (Nat.beq F))) = CLeft0.certs.map (fun c => c.M.F) ++ CLeft1.certs.map (fun c => c.M.F) ++ CLeft2.certs.map (fun c => c.M.F) ++ CLeft3.certs.map (fun c => c.M.F) ++ CLeft4.certs.map (fun c => c.M.F) ++ CLeft5.certs.map (fun c => c.M.F) := by decide +kernel
theorem isoCHard3 : isosQ 15 (CHard3.certs.map fun c => c.M.F) ICHard3 = true := by decide +kernel
theorem isoCHard8 : isosQ 15 (CHard8.certs.map fun c => c.M.F) ICHard8 = true := by decide +kernel
theorem small : ∀ F ∈ CLeft0.certs.map (fun c => c.M.F) ++ CLeft1.certs.map (fun c => c.M.F) ++ CLeft2.certs.map (fun c => c.M.F) ++ CLeft3.certs.map (fun c => c.M.F) ++ CLeft4.certs.map (fun c => c.M.F) ++ CLeft5.certs.map (fun c => c.M.F), SOutL h30 c0 (full h30 (triQ 30 15 F)) := fun F hF => by
  simp only [List.mem_append, or_assoc] at hF
  rcases hF with hF | hF | hF | hF | hF | hF
  all_goals (obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_out h30 c)
theorem large : ∀ F ∈ hard, SOutL h30 c0 (full h30 (triQ 30 15 F)) := fun F hF => by
  unfold hard at hF
  simp only [List.mem_append, or_assoc] at hF
  rcases hF with hF | hF
  · exact isos_out h30 (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_out h30 c) isoCHard3 F hF
  · exact isos_out h30 (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_out h30 c) isoCHard8 F hF
/-- **The 3603 triangulations `GenL.left` have no realization by 15 lines.** -/
theorem all : ∀ F ∈ GenL.left, SOutL h30 c0 (full h30 (triQ 30 15 F)) := outs_of h30 codes small large
/-- the same in the form of the main theorem -/
theorem out : ∀ l ∈ GenL.left.map fun F => full h30 (triQ 30 15 F), SOutL h30 c0 l := fun l hl => by
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hl
  exact all F hF
end L15.COut
#print axioms L15.COut.out
