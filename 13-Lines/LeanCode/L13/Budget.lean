import Lines.Total
import Tammes.DegSat
import L13.T32

namespace Rows.Budget13
open L13 Tammes Tammes.CertK
local notation "c0" => (7681374/10000000 : ℝ)
set_option maxRecDepth 100000
def coeff : Side := (-1240,40,4,25)
theorem price : TileBound c0 coeff coeff coeff (-136688843) := by
  have sm : small 33 T32.rows = true := by decide +kernel
  have ix : (idx 33).length = lanes 33 := by decide +kernel
  have tab : Grid c0 33 T32.rows :=
    fun f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht => Tammes.Grid.Cov.grid T32.cov (by norm_num) f₀ f₁ f₂ M h₀ h₁ h₂ h₃ h₄ h₅ ht
  exact row_sound tab (small_sound sm) (tbOf_ok ix (small_sound sm)) (r := (coeff,coeff,coeff,(-136688843 : ℤ))) (by decide +kernel)
open Lines Hull27 Finset
open scoped RealInnerProductSpace
/-- Each projective edge has four lifted darts. -/
theorem budget {T : Atlas 26} {τ : Equiv.Perm (Fin 26)} {Y : Fin 26 → V}
    {R g : Fin 26 → Fin 26 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    (∑ x, ∑ u ∈ T.nbr x, Rows.ex c0 Y x u)/4 < 11711/1000 := by
  have h := Rows.sum_ex H s (by norm_num) (-620) 40 4 25 (-136688843) (by norm_num) (by norm_num) price
  norm_num at h
  linarith only [h, Real.pi_lt_d20]
#print axioms budget
end Rows.Budget13
