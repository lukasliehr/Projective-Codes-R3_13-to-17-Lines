import Lines.CertPairEnd
import L16.CTab
import L16.CBest
import L16.Loc

/-! # 16 lines: the triangulation of the best configuration has only this realization

The tree of boxes in L16/CBest.lean leads from the whole space to one box, and this box lies in the neighbourhood of `L16.local_unique`. -/

set_option maxRecDepth 100000
noncomputable section
namespace L16.CEnd
open Tammes Lines Lines.Pair

/-- the reference triangulation `L16.half` as a numeral -/
noncomputable def G : ℕ := 1487699778261249286440784009163692651401677234692402475127193385752682516618438116329417456122199022778862029608532027348712540579744686680955068307694579469033856
/-- the renumbering from the labels of the certificate to those of `L16.half`, and back -/
noncomputable def V : ℕ := 30733287903123251936162643120147269120
noncomputable def W : ℕ := 39897832882090651069899215002994869760
/-- the exit of the tree -/
noncomputable def Z : ℕ := CBest.Ex0.headD 0

theorem G_half : triQ 32 16 G = half := by decide +kernel
theorem faces_eq : full h32 (triQ 32 16 G) = faces := by rw [G_half]; rfl
theorem iso : isoQ 16 CBest.c0.M.F G V W = true := by decide +kernel
theorem Ls_eq : CBest.Ex0 = [Z] := by decide +kernel
theorem ends : endQ 16 CBest.c0.M.EL edges 7946553 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) 33 1000 W Z = true := by decide +kernel

theorem near : SNearsL h32 c0 c edges faces [prod] (33 / 1000) := by
  have q := cert_into h32 CBest.c0
  have q2 : Into h32 c0 CBest.c0.M.F CBest.c0.M.EL (rootQ CBest.c0.M.EL.length) [Z] := Ls_eq ▸ q.2
  have := nears_of h32 c0_nonneg c0_lt_one q.1 rfl q2 iso (by unfold c0; norm_num) ends c_le_c0
  rw [faces_eq] at this
  have e : ((33 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ) = 33 / 1000 := by norm_num
  rw [e] at this
  exact this

theorem c_ge : -1 ≤ c := by have := c_pos; linarith

/-- **Every realization of the triangulation of the best configuration is this configuration.** -/
theorem fin : SEndL h32 c0 c faces fun Y => CongruentL Y X :=
  SNearsL.toEnd c_ge near fun p hp => by
    obtain rfl : p = prod := by simpa using hp
    exact local_unique
end L16.CEnd
#print axioms L16.CEnd.fin
