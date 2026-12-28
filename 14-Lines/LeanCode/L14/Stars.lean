import Lines.Star
import Tammes.DegSat
import Tammes.DegSlow
import Shared.L14.T32
namespace Rows.Stars14
open L14 Tammes Tammes.CertK Lines Hull27 Finset
local notation "c0" => (7806222/10000000 : ℝ)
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
variable {T : Atlas 28} {τ : Equiv.Perm (Fin 28)} {Y : Fin 28 → V}
  {R g : Fin 28 → Fin 28 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (u : Fin 28)
private theorem face3 : TileBound c0 (647,0,0,0) (647,0,0,0) (0,0,0,-384) (47511624) :=
  signed_checked ((647,0,0,0),(647,0,0,0),(0,0,0,-384),(47511624 : ℤ)) (by decide +kernel)
include H s in
theorem deg3 (h : (T.nbr u).card = 3) :
    (4922685 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (647) 0 384 (47511624) face3
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
private theorem face4 : TileBound c0 (431,0,0,0) (431,0,0,0) (0,0,0,-256) (31633910) :=
  signed_checked ((431,0,0,0),(431,0,0,0),(0,0,0,-256),(31633910 : ℤ)) (by decide +kernel)
include H s in
theorem deg4 (h : (T.nbr u).card = 4) :
    (3036219 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (431) 0 256 (31633910) face4
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg5 (h : (T.nbr u).card = 5) :
    (1150691 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y (T.turn x u) x := by
  have z := Rows.sum_star H s u (431) 0 256 (31633910) face4
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
private theorem face6 : TileBound c0 (-1289,0,0,-384) (-1289,0,0,-384) (0,0,0,0) (-94345968) :=
  tile_checked ((-1289,0,0,-384),(-1289,0,0,-384),(0,0,0,0),(-94345968 : ℤ)) (by decide +kernel)
include H s in
theorem deg6 (h : (T.nbr u).card = 6) :
    (701309 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1289) 384 0 (-94345968) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg7 (h : (T.nbr u).card = 7) :
    (2575795 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1289) 384 0 (-94345968) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg8 (h : (T.nbr u).card = 8) :
    (4450281 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1289) 384 0 (-94345968) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg9 (h : (T.nbr u).card = 9) :
    (6324767 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-1289) 384 0 (-94345968) face6
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
private theorem face10 : TileBound c0 (-215,0,0,-64) (-215,0,0,-64) (0,0,0,0) (-15731329) :=
  tile_checked ((-215,0,0,-64),(-215,0,0,-64),(0,0,0,0),(-15731329 : ℤ)) (by decide +kernel)
include H s in
theorem deg10 (h : (T.nbr u).card = 10) :
    (8199417 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-215) 64 0 (-15731329) face10
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
include H s in
theorem deg11 (h : (T.nbr u).card = 11) :
    (10074738 / 1000000 : ℝ) ≤ ∑ x ∈ T.nbr u, ex c0 Y u x := by
  have z := Rows.sum_star H s u (-215) 64 0 (-15731329) face10
  rw [h] at z
  norm_num at z
  linarith only [z, Real.pi_gt_d20, Real.pi_lt_d20]
#print axioms deg9
end Rows.Stars14
