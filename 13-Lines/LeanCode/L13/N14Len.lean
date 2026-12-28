import L13.N14LenK
import L13.SparseL
import Tammes.DegSlow
import Lines.GenLen
import Lines.GenExit

/-! # No 14 lines at the threshold of 13 lines: the exit of the search by the length of the edges is sound

The inequalities for faces and stars are those for 13 lines (L13/Budget.lean, L13/SparseL.lean); for 14 lines the total excess of the edges is at most 6.194. -/

namespace L13.N14.Stars
open Rows L13 Tammes Tammes.CertK Lines Hull27 Finset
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
variable {T : Atlas 28} {τ : Equiv.Perm (Fin 28)} {Y : Fin 28 → V}
  {R g : Fin 28 → Fin 28 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (u : Fin 28)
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
end L13.N14.Stars

namespace L13.N14
open Rows L13 Tammes Tammes.CertK Lines Lines.Gen Hull27 Finset Rows.Sparse Rows.Sparse.N13
open scoped RealInnerProductSpace
local notation "c0" => (7681374/10000000 : ℝ)
/-- Each projective edge has four lifted darts. -/
theorem budget {T : Atlas 28} {τ : Equiv.Perm (Fin 28)} {Y : Fin 28 → V}
    {R g : Fin 28 → Fin 28 → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    (∑ x, ∑ u ∈ T.nbr x, Rows.ex c0 Y x u)/4 < 6194000/1000000 := by
  have h := Rows.sum_ex H s (by norm_num) (-620) 40 4 25 (-136688843) (by norm_num) (by norm_num) Rows.Budget13.price
  norm_num at h
  linarith only [h, Real.pi_lt_d20]

local notation "c₀" => (7681374/10000000 : ℝ)
def pr : Prices := ⟨6194000,2536275,starFee,pathFee⟩

theorem bounds {τ : Equiv.Perm (Fin 28)} {T : Atlas 28} {Y : Fin 28 → V}
    {R g : Fin 28 → Fin 28 → ℝ} (H : IsHullA τ T c₀ Y R g) (sep : Sep c₀ Y) : Bounds pr T c₀ Y := by
  constructor
  · have hb := budget H sep
    change 1000000 * _ ≤ 4 * (6194000 : ℝ)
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


theorem debt_ok : Debt pr L13.Gen.debt := by
  constructor
  · intro d hd
    interval_cases d <;> (simp only [pr, starFee]; decide)
  · intro r hr
    interval_cases r <;> (simp only [pr, pathFee]; decide)


theorem exits_sound {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ} {D : ℕ} {cost : Fin 28 → ℕ} {Goal : Prop} (h : 28 = 14 + 14) (H : IsHullA (tau h) T c₀ Y R g) (s : Sep c₀ Y)
    (Q : Quo T (tau h)) (E t o K H' Z G s' : ℕ) (φ : ℕ → Fin 28) (ok : exits E t o K H' Z G s' = true) (r : Real T (tau h) D cost 14 K H' Z G s' φ) : Goal :=
  (exitL_sound H s (by norm_num) (by norm_num) (by norm_num) (bounds H s) Q (by norm_num) debt_ok ok r).elim
end L13.N14
#print axioms L13.N14.exits_sound
