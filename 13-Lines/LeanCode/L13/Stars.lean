import Lines.Star
import Tammes.DegSat
import Tammes.DegSlow
import L13.T32
namespace Rows.Stars13
open L13 Tammes Tammes.CertK Lines Hull27 Finset
local notation "c0" => (7681374/10000000 : ℝ)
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
variable {T : Atlas 26} {τ : Equiv.Perm (Fin 26)} {Y : Fin 26 → V}
  {R g : Fin 26 → Fin 26 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (u : Fin 26)
private theorem face3 : TileBound c0 (855,0,0,0) (855,0,0,0) (0,0,0,-512) (62986166) :=
  signed_checked ((855,0,0,0),(855,0,0,0),(0,0,0,-512),(62986166 : ℤ)) (by decide +kernel)
include H s in
theorem deg3 (h : (T.nbr u).card = 3) :
    (4861026 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (855) 0 512 (62986166) face3
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg4 (h : (T.nbr u).card = 4) :
    (2983892 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (855) 0 512 (62986166) face3
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
private theorem face5 : TileBound c0 (641,0,0,0) (641,0,0,0) (0,0,0,-384) (47215242) :=
  signed_checked ((641,0,0,0),(641,0,0,0),(0,0,0,-384),(47215242 : ℤ)) (by decide +kernel)
include H s in
theorem deg5 (h : (T.nbr u).card = 5) :
    (1107512 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (641) 0 384 (47215242) face5
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
private theorem face6 : TileBound c0 (-213,0,0,-64) (-213,0,0,-64) (0,0,0,0) (-15651898) :=
  tile_checked ((-213,0,0,-64),(-213,0,0,-64),(0,0,0,0),(-15651898 : ℤ)) (by decide +kernel)
include H s in
theorem deg6 (h : (T.nbr u).card = 6) :
    (739496 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-213) 64 0 (-15651898) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
private theorem face7 : TileBound c0 (-1279,0,0,-384) (-1279,0,0,-384) (0,0,0,0) (-93971209) :=
  tile_checked ((-1279,0,0,-384),(-1279,0,0,-384),(0,0,0,0),(-93971209 : ℤ)) (by decide +kernel)
include H s in
theorem deg7 (h : (T.nbr u).card = 7) :
    (2605486 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1279) 384 0 (-93971209) face7
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg8 (h : (T.nbr u).card = 8) :
    (4472527 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1279) 384 0 (-93971209) face7
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg9 (h : (T.nbr u).card = 9) :
    (6339567 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1279) 384 0 (-93971209) face7
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg10 (h : (T.nbr u).card = 10) :
    (8206607 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1279) 384 0 (-93971209) face7
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg11 (h : (T.nbr u).card = 11) :
    (10073647 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1279) 384 0 (-93971209) face7
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
#print axioms deg9
end Rows.Stars13
