import Lines.CertPairEnd
import L15.CTab
import L15.CBest
import L15.Loc

/-! # 15 lines: from the whole space to the neighbourhood of the best configuration

The tree of boxes in L15/CBest.lean leads from the whole space to 1 box in the neighbourhood of the local theorem. -/

set_option maxRecDepth 100000
noncomputable section
namespace L15.CEnd
open Tammes Lines Lines.Pair

/-- the reference triangulation `L15.half` as a numeral -/
noncomputable def G : ℕ := 8530600039706129239371200275222103179165009281918991660562630497882829734594765279534492557645982995626227564915695013237889803879021137701375779545152
/-- the renumberings from the labels of the certificate to those of `L15.half`, and back -/
noncomputable def D : List (ℕ × ℕ) := [(26186501279564617798103313219125250, 135182580974644365430948315332084225)]

theorem G_half : triQ 30 15 G = L15.half := by decide +kernel
theorem faces_eq : full L15.h30 (triQ 30 15 G) = L15.faces := by rw [G_half]; rfl
theorem iso : (D.all fun d => isoQ 15 CBest.c0.M.F G d.1 d.2) = true := by decide +kernel
theorem ends_ok : CBest.Ex0.all (atQ 15 CBest.c0.M.EL L15.edges 7865586 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) 11 400 D) = true := by decide +kernel

/-- **Every realization of the triangulation is near to the best configuration.** -/
theorem near {c : ℝ} (cc : c ≤ c0) : SNearsL L15.h30 c0 c L15.edges L15.faces [prod] (11 / 400) := by
  have q := cert_into L15.h30 CBest.c0
  have := nears_ends L15.h30 c0_nonneg c0_lt_one q.1 q.2 (by simp [D]) iso ends_ok (by unfold c0; norm_num) cc
  rw [faces_eq] at this
  have e : ((11 : ℤ) : ℝ) / ((400 : ℤ) : ℝ) = 11 / 400 := by norm_num
  rw [e] at this
  exact this
end L15.CEnd
#print axioms L15.CEnd.near
