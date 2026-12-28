import Shared.L14.SparseL
import Lines.SparseL
import Shared.L14.Budget
import L14.Stars

noncomputable section
namespace Rows.Sparse.N14
open Lines Tammes Hull27
open Finset
local notation "c₀" => (7806222/10000000 : ℝ)
theorem bounds {τ : Equiv.Perm (Fin 28)} {T : Atlas 28} {Y : Fin 28 → V}
    {R g : Fin 28 → Fin 28 → ℝ} (H : IsHullA τ T c₀ Y R g) (sep : Sep c₀ Y) : Bounds pr T c₀ Y := by
  constructor
  · have hb := Rows.Budget14.budget H sep
    change 1000000 * _ ≤ 4 * (11229000 : ℝ)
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
    · have h := Rows.Stars14.deg3 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars14.deg4 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars14.deg5 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars14.deg6 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars14.deg7 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars14.deg8 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars14.deg9 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars14.deg10 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars14.deg11 H sep v hd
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

/-- Realizability and a successful L exit are incompatible at this case threshold. -/
theorem noL {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ}
    (hull : IsHullA (tau (n := 14) rfl) T c₀ Y R g) (sep : Sep c₀ Y)
    {D K H Z G s : ℕ} {cost : Fin 28 → ℕ} {φ : ℕ → Fin 28} {ds : List Demand}
    (r : Gen.Real T (tau (n := 14) rfl) D cost 14 K H Z G s φ) (ok : okL pr ds K H Z G = true) : False :=
  okL_sound hull sep (by norm_num) (by norm_num) (by norm_num) (bounds hull sep) r ok
end Rows.Sparse.N14
#print axioms Rows.Sparse.N14.noL
