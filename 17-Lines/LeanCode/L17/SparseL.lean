import Lines.SparseL
import L17.Budget
import L17.Stars

noncomputable section
namespace Rows.Sparse.N17
open Lines Tammes Hull27
open Finset
local notation "c₀" => (8167897/10000000 : ℝ)
def starFee (k : ℕ) : ℕ := if k = 3 then 5101680 else if k = 4 then 3188168 else if k = 5 then 1276200 else if k = 6 then 589239 else if k = 7 then 2485952 else if k = 8 then 4382666 else if k = 9 then 6279494 else if k = 10 then 8177129 else if k = 11 then 10074765 else 0
def pathFee (k : ℕ) : ℕ := if k = 3 then 5187312 else if k = 4 then 2394688 else if k = 5 then 212125 else 0
def pr : Prices := ⟨13103000,2633580,starFee,pathFee⟩

theorem bounds {τ : Equiv.Perm (Fin 34)} {T : Atlas 34} {Y : Fin 34 → V}
    {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA τ T c₀ Y R g) (sep : Sep c₀ Y) : Bounds pr T c₀ Y := by
  constructor
  · have hb := Rows.Budget17.budget H sep
    change 1000000 * _ ≤ 4 * (13103000 : ℝ)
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
    · have h := Rows.Stars17.deg3 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars17.deg4 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars17.deg5 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars17.deg6 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars17.deg7 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars17.deg8 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars17.deg9 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars17.deg10 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
    · have h := Rows.Stars17.deg11 H sep v hd
      norm_num [pr,starFee] at *
      linarith only [h]
  · intro k pos
    have ran : 3 ≤ k ∧ k ≤ 5 := by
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
    · have up : Real.sqrt 5 < 2236067977500/1000000000000 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      norm_num [pr,pathFee,Real.cos_pi_div_five]
      linarith only [up]

/-- Realizability and a successful L exit are incompatible at this case threshold. -/
theorem noL {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ}
    (hull : IsHullA (tau (n := 17) rfl) T c₀ Y R g) (sep : Sep c₀ Y)
    {D K H Z G s : ℕ} {cost : Fin 34 → ℕ} {φ : ℕ → Fin 34} {ds : List Demand}
    (r : Gen.Real T (tau (n := 17) rfl) D cost 17 K H Z G s φ) (ok : okL pr ds K H Z G = true) : False :=
  okL_sound hull sep (by norm_num) (by norm_num) (by norm_num) (bounds hull sep) r ok
end Rows.Sparse.N17
#print axioms Rows.Sparse.N17.noL
