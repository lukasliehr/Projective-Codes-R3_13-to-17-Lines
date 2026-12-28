import Shared.L14.N15LenK
import Shared.L14.SparseL
import Tammes.DegSlow
import Lines.GenLen
import Lines.GenExit

/-! # No 15 lines at the threshold of 14 lines: the exit of the search by the length of the edges is sound

The inequalities for faces and stars are those for 14 lines (Shared/L14/Budget.lean, Shared/L14/SparseL.lean); for 15 lines the total excess of the edges is at most 5.66. -/

namespace L14.N15.Stars
open Rows L14 Tammes Tammes.CertK Lines Hull27 Finset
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
variable {T : Atlas 30} {τ : Equiv.Perm (Fin 30)} {Y : Fin 30 → V}
  {R g : Fin 30 → Fin 30 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (u : Fin 30)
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
end L14.N15.Stars

namespace L14.N15
open Rows L14 Tammes Tammes.CertK Lines Lines.Gen Hull27 Finset Rows.Sparse Rows.Sparse.N14
open scoped RealInnerProductSpace
local notation "c0" => (7806222/10000000 : ℝ)
/-- Each projective edge has four lifted darts. -/
theorem budget {T : Atlas 30} {τ : Equiv.Perm (Fin 30)} {Y : Fin 30 → V}
    {R g : Fin 30 → Fin 30 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    (∑ x, ∑ u ∈ T.nbr x, Rows.ex c0 Y x u)/4 < 5660000/1000000 := by
  have h := Rows.sum_ex H s (by norm_num) (-506) 32 2 19 (-111117308) (by norm_num) (by norm_num) Rows.Budget14.price
  norm_num at h
  linarith only [h, Real.pi_lt_d20]

local notation "c₀" => (7806222/10000000 : ℝ)
def pr : Prices := ⟨5660000,2561245,starFee,pathFee⟩

theorem bounds {τ : Equiv.Perm (Fin 30)} {T : Atlas 30} {Y : Fin 30 → V}
    {R g : Fin 30 → Fin 30 → ℝ} (H : IsHullA τ T c₀ Y R g) (sep : Sep c₀ Y) : Bounds pr T c₀ Y := by
  constructor
  · have hb := budget H sep
    change 1000000 * _ ≤ 4 * (5660000 : ℝ)
    linarith only [hb]
  · norm_num [pr]
  · intro v
    dsimp only
    generalize hd : (T.nbr v).card = k
    intro pos
    have ran : 3 ≤ k ∧ k ≤ 11 := by
      change 0 < starFee k at pos
      unfold starFee at pos
      split_ifs at pos <;> omega
    obtain ⟨klo,khi⟩ := ran
    interval_cases k
    · have h := Stars.deg3 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Stars.deg4 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Stars.deg5 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Stars.deg6 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Stars.deg7 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Stars.deg8 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Stars.deg9 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Stars.deg10 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Stars.deg11 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
  · intro k pos
    have ran : 3 ≤ k ∧ k ≤ 4 := by
      change 0 < pathFee k at pos
      unfold pathFee at pos
      split_ifs at pos <;> omega
    obtain ⟨klo,khi⟩ := ran
    interval_cases k
    · norm_num [pr,pathFee,Real.cos_pi_div_three]
    · have up : Real.sqrt 2 < 1414213562374/1000000000000 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      norm_num [pr,pathFee,Real.cos_pi_div_four]
      linarith only [up]


theorem debt_ok : Debt pr L14.Gen.debt := by
  constructor
  · intro d hd
    interval_cases d <;> (simp only [pr, starFee]; decide)
  · intro r hr
    interval_cases r <;> (simp only [pr, pathFee]; decide)


theorem exits_sound {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ} {D : ℕ} {cost : Fin 30 → ℕ} {Goal : Prop} (h : 30 = 15 + 15) (H : IsHullA (tau h) T c₀ Y R g) (s : Sep c₀ Y)
    (Q : Quo T (tau h)) (E t o K H' Z G s' : ℕ) (φ : ℕ → Fin 30) (ok : exits E t o K H' Z G s' = true) (r : Real T (tau h) D cost 15 K H' Z G s' φ) : Goal :=
  (exitL_sound H s (by norm_num) (by norm_num) (by norm_num) (bounds H s) Q (by norm_num) debt_ok ok r).elim
end L14.N15
#print axioms L14.N15.exits_sound
