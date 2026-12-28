import Lines.CertPairEnd
import L13.CTab
import L13.CBest
import L13.Loc

/-! # 13 lines: from the whole space to the neighbourhood of the best configuration

The tree of boxes in L13/CBest.lean leads from the whole space to 1 box in the neighbourhood of the local theorem. -/

set_option maxRecDepth 100000
noncomputable section
namespace L13.CEnd
open Tammes Lines Lines.Pair

/-- the reference triangulation `L13.half` as a numeral -/
noncomputable def G : ℕ := 4191926678937848119859093344599036125858359372159620554893191782620043412470404383635330466428466220837592785624069665547547123904
/-- the renumberings from the labels of the certificate to those of `L13.half`, and back -/
noncomputable def D : List (ℕ × ℕ) := [(1981951683766141060181478150936, 1984731084671683733133432784911)]

theorem G_half : triQ 26 13 G = L13.half := by decide +kernel
theorem faces_eq : full L13.h26 (triQ 26 13 G) = L13.faces := by rw [G_half]; rfl
theorem iso : (D.all fun d => isoQ 13 CBest.p0.c.M.F G d.1 d.2) = true := by decide +kernel
theorem ends_ok : CBest.Ex0.all (atQ 13 CBest.p0.c.M.EL L13.edges 7681374 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) 127 4000 D) = true := by decide +kernel

/-- **Every realization of the triangulation is near to the best configuration.** -/
theorem near {c : ℝ} (cc : c ≤ c0) : SNearsL L13.h26 c0 c L13.edges L13.faces [prod] (127 / 4000) := by
  have q := cert_intoP L13.h26 CBest.p0
  have := nears_ends L13.h26 c0_nonneg c0_lt_one q.1 q.2 (by simp [D]) iso ends_ok (by unfold c0; norm_num) cc
  rw [faces_eq] at this
  have e : ((127 : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) = 127 / 4000 := by norm_num
  rw [e] at this
  exact this
end L13.CEnd
#print axioms L13.CEnd.near
