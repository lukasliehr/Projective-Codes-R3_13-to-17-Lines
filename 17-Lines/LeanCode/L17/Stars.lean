import Lines.Star
import Tammes.DegCase
import Tammes.DegSlow
import L17.T32
namespace Rows.Stars17
open L17 Tammes Tammes.CertK Lines Hull27 Finset
local notation "c0" => (8167897/10000000 : ℝ)
set_option maxRecDepth 100000
private theorem tile_checked (r : Row) (hr : rowOK (tbOf 33 T32.rows) r = true) :
    TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  have sm : small 33 T32.rows = true := by decide +kernel
  have ix : (idx 33).length = lanes 33 := by decide +kernel
  have tab : Grid c0 33 T32.rows :=
    fun f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht => Tammes.Grid.Cov.grid T32.cov (by norm_num) f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht
  exact row_sound tab (small_sound sm) (tbOf_ok ix (small_sound sm)) hr
private theorem signed_checked (r : Row) (hr : DegSlow.slowOK 33 T32.rows r = true) :
    TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  have tab : Grid c0 33 T32.rows :=
    fun f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht => Tammes.Grid.Cov.grid T32.cov (by norm_num) f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht
  exact DegSlow.slow_sound tab hr
open scoped RealInnerProductSpace
variable {T : Atlas 34} {τ : Equiv.Perm (Fin 34)} {Y : Fin 34 → V}
  {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (u : Fin 34)
private theorem face3 : TileBound c0 (221,0,0,0) (221,0,0,0) (0,0,0,-128) (16068746) :=
  signed_checked ((221,0,0,0),(221,0,0,0),(0,0,0,-128),(16068746 : ℤ)) (by decide +kernel)
include H s in
theorem deg3 (h : (T.nbr u).card = 3) :
    (5101680 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (221) 0 128 (16068746) face3
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
private theorem face4 : TileBound c0 (883,0,0,0) (883,0,0,0) (0,0,0,-512) (64155000) :=
  signed_checked ((883,0,0,0),(883,0,0,0),(0,0,0,-512),(64155000 : ℤ)) (by decide +kernel)
include H s in
theorem deg4 (h : (T.nbr u).card = 4) :
    (3188168 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (883) 0 512 (64155000) face4
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg5 (h : (T.nbr u).card = 5) :
    (1276200 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (883) 0 512 (64155000) face4
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
private theorem face6 : TileBound c0 (-1319,0,0,-384) (-1319,0,0,-384) (0,0,0,0) (-95464729) :=
  tile_checked ((-1319,0,0,-384),(-1319,0,0,-384),(0,0,0,0),(-95464729 : ℤ)) (by decide +kernel)
include H s in
theorem deg6 (h : (T.nbr u).card = 6) :
    (589239 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1319) 384 0 (-95464729) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg7 (h : (T.nbr u).card = 7) :
    (2485952 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1319) 384 0 (-95464729) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg8 (h : (T.nbr u).card = 8) :
    (4382666 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1319) 384 0 (-95464729) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
private theorem face9 : TileBound c0 (-55,0,0,-16) (-55,0,0,-16) (0,0,0,0) (-3979630) :=
  tile_checked ((-55,0,0,-16),(-55,0,0,-16),(0,0,0,0),(-3979630 : ℤ)) (by decide +kernel)
include H s in
theorem deg9 (h : (T.nbr u).card = 9) :
    (6279494 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-55) 16 0 (-3979630) face9
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg10 (h : (T.nbr u).card = 10) :
    (8177129 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-55) 16 0 (-3979630) face9
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg11 (h : (T.nbr u).card = 11) :
    (10074765 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-55) 16 0 (-3979630) face9
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
#print axioms deg9
end Rows.Stars17
