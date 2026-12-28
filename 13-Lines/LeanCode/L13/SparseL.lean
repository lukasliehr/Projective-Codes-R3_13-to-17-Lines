import Lines.SparseL
import L13.Budget
import L13.Stars

noncomputable section
namespace Rows.Sparse.N13
open Lines Tammes Hull27
open Finset
local notation "c₀" => (7681374/10000000 : ℝ)
def starFee (k : ℕ) : ℕ := if k = 3 then 4861026 else if k = 4 then 2983892 else if k = 5 then 1107512 else if k = 6 then 739496 else if k = 7 then 2605486 else if k = 8 then 4472527 else if k = 9 then 6339567 else if k = 10 then 8206607 else if k = 11 then 10073647 else 0
def pathFee (k : ℕ) : ℕ := if k = 3 then 3469348 else if k = 4 then 1052875 else 0
def pr : Prices := ⟨11711000,2536275,starFee,pathFee⟩

theorem bounds {τ : Equiv.Perm (Fin 26)} {T : Atlas 26} {Y : Fin 26 → V}
    {R g : Fin 26 → Fin 26 → ℝ} (H : IsHullA τ T c₀ Y R g) (sep : Sep c₀ Y) : Bounds pr T c₀ Y := by
  constructor
  · have hb := Rows.Budget13.budget H sep
    change 1000000 * _ ≤ 4 * (11711000 : ℝ)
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
    · have h := Rows.Stars13.deg3 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars13.deg4 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars13.deg5 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars13.deg6 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars13.deg7 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars13.deg8 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars13.deg9 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars13.deg10 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars13.deg11 H sep v hd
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
theorem noL {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}
    (hull : IsHullA (tau (n := 13) rfl) T c₀ Y R g) (sep : Sep c₀ Y)
    {D K H Z G s : ℕ} {cost : Fin 26 → ℕ} {φ : ℕ → Fin 26} {ds : List Demand}
    (r : Gen.Real T (tau (n := 13) rfl) D cost 13 K H Z G s φ) (ok : okL pr ds K H Z G = true) : False :=
  okL_sound hull sep (by norm_num) (by norm_num) (by norm_num) (bounds hull sep) r ok
end Rows.Sparse.N13
#print axioms Rows.Sparse.N13.noL
