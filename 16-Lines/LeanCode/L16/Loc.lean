import Lines.Loc
import L16.LocK
import L16.Main

/-! # 16 lines: local uniqueness

`local_unique`: 16 lines with coherence at most `c` whose inner products on the edges of the hull differ by at most `33 / 1000` from those of the best configuration (and with the same
orientation of the faces) are congruent to it. Data: L16/LocData.lean, checks: L16/LocK.lean. -/

noncomputable section
namespace L16
open Tammes Lines Lines.LocK Tammes.Loc.K
open scoped RealInnerProductSpace

/-- all 90 edges of the hull: one of each antipodal pair, then the antipodes -/
def edges : List (Fin 32 × Fin 32) := (spokes ++ bases) ++ (spokes ++ bases).map fun e => (tau h32 e.1, tau h32 e.2)

/-- the inner products of the points, 12 decimals of the coordinates -/
def prod (i j : Fin 32) : ℝ := (gr LocData.inst.T i j : ℝ) / 10 ^ 24

/-! ## the coordinates with 13 digits -/

theorem r5_near : |√5 - 22360679774998 / 10 ^ 13| ≤ 1 / 10 ^ 12 := by
  have h := r5
  have p := Real.sqrt_nonneg 5
  rw [abs_le]; constructor <;> nlinarith

theorem a_near : |a - 5257311121191 / 10 ^ 13| ≤ 1 / 10 ^ 12 := by
  have h := a_sq
  have p := a_pos
  have q := abs_le.mp r5_near
  rw [abs_le]; constructor <;> nlinarith [q.1, q.2]

theorem b_near : |b - 5773502691896 / 10 ^ 13| ≤ 1 / 10 ^ 12 := by
  have h := b_sq
  have p := b_pos
  rw [abs_le]; constructor <;> nlinarith

/-- `10¹³ a`, `10¹³ b` -/
def s0 (i : Fin 16) : ℤ := if i < 6 then 5257311121191 else 5773502691896

theorem s_near (i : Fin 16) : |s i - (s0 i : ℝ) / 10 ^ 13| ≤ 1 / 10 ^ 12 ∧ 0 ≤ (s0 i : ℝ) ∧ (s0 i : ℝ) ≤ 6000000000000 := by
  unfold s s0
  split
  · exact ⟨by push_cast; exact a_near, by norm_num, by norm_num⟩
  · exact ⟨by push_cast; exact b_near, by norm_num, by norm_num⟩

theorem entries : ∀ (i : Fin 16) (m : Fin 3), |(P i m).1| + |(P i m).2| ≤ 2 ∧ |(P i m).2| ≤ 1 ∧
    |s0 i * ((P i m).1 * 10 ^ 13 + (P i m).2 * 22360679774998) - 2 * 10 ^ 14 * co LocData.inst.T i m| ≤ 10 ^ 15 := by decide +kernel
theorem antipodes : ∀ (i : Fin 16) (m : Fin 3), co LocData.inst.T (i + 16) m = -co LocData.inst.T i m := by decide +kernel

theorem near1 (i : Fin 16) (m : Fin 3) : |X i m - (co LocData.inst.T i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11 := by
  obtain ⟨e1, e2, e3⟩ := entries i m
  obtain ⟨n1, n2, n3⟩ := s_near i
  have r := r5_near
  have rh := r5_hi
  have rl := r5_lo
  rw [coord]
  generalize P i m = pq at *
  obtain ⟨p, q⟩ := pq
  simp only at e1 e2 e3 ⊢
  generalize s i = x at *
  generalize s0 i = y at *
  generalize co LocData.inst.T i m = t at *
  have e1' : |(p : ℝ)| + |(q : ℝ)| ≤ 2 := by exact_mod_cast e1
  have e2' : |(q : ℝ)| ≤ 1 := by exact_mod_cast e2
  have e3' : |(y : ℝ) * (p * 10 ^ 13 + q * 22360679774998) - 2 * 10 ^ 14 * t| ≤ 10 ^ 15 := by exact_mod_cast e3
  have b1 : |((p : ℝ) + q * √5) / 2| ≤ 2 := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 5)]
    nlinarith [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)]
  have z1 : |(x - y / 10 ^ 13) * ((p + q * √5) / 2)| ≤ 1 / 10 ^ 12 * 2 := by rw [abs_mul]; exact mul_le_mul n1 b1 (abs_nonneg _) (by norm_num)
  have z2 : |(y : ℝ) / 10 ^ 13 * (q / 2) * (√5 - 22360679774998 / 10 ^ 13)| ≤ 3 / 10 * (1 / 10 ^ 12) := by
    rw [abs_mul]
    refine mul_le_mul ?_ r (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_two]
    have : (y : ℝ) / 10 ^ 13 ≤ 6 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith [abs_nonneg (q : ℝ), div_nonneg n2 (by positivity : (0 : ℝ) ≤ 10 ^ 13)]
  have z3 : |((y : ℝ) * (p * 10 ^ 13 + q * 22360679774998) - 2 * 10 ^ 14 * t) / (2 * 10 ^ 26)| ≤ 5 / 10 ^ 12 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * 10 ^ 26), div_le_iff₀ (by positivity)]
    refine e3'.trans (by norm_num)
  have e : x * (((p : ℝ) + q * √5) / 2) - (t : ℝ) / 10 ^ 12 = (x - y / 10 ^ 13) * ((p + q * √5) / 2) + (y : ℝ) / 10 ^ 13 * (q / 2) * (√5 - 22360679774998 / 10 ^ 13)
      + ((y : ℝ) * (p * 10 ^ 13 + q * 22360679774998) - 2 * 10 ^ 14 * t) / (2 * 10 ^ 26) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add z1 z2)) z3).trans (by norm_num))

theorem near : NearT LocData.inst.T (lift h32 X) := fun k m => by
  rcases lab_or h32 k with ⟨i, rfl | rfl⟩
  · rw [lift_lab]; exact near1 i m
  · rw [lift_tau, lift_lab]
    have v : ((tau h32 (lab h32 i) : Fin 32) : ℕ) = i + 16 := by rw [tau_lab]
    have := near1 i m
    rw [v, antipodes, PiLp.neg_apply]
    push_cast
    rw [← abs_neg]; convert this using 2; ring

theorem con : ∀ i j : Fin 32, ((i : ℕ), (j : ℕ)) ∈ LocData.inst.C → ⟪lift h32 X i, lift h32 X j⟫ = c ∧ i ≠ j := fun i j h => by
  have := (by decide +kernel : ∀ i j : Fin 32, ((i : ℕ), (j : ℕ)) ∈ LocData.inst.C → i ≠ j ∧ lineOf h32 i ≠ lineOf h32 j ∧ kind (lineOf h32 i) (lineOf h32 j) = 0 ∧
    sgn i * sgn j * (G (lineOf h32 i) (lineOf h32 j)).1 = (val (kind (lineOf h32 i) (lineOf h32 j))).1 ∧
    sgn i * sgn j * (G (lineOf h32 i) (lineOf h32 j)).2 = (val (kind (lineOf h32 i) (lineOf h32 j))).2) i j h
  exact ⟨by rw [lift_kind _ _ this.2.1 this.2.2.2, this.2.2.1]; rfl, this.1⟩

/-- **Local uniqueness for 16 lines.** -/
theorem local_unique : SUniqueL h32 c X edges faces prod (33 / 1000) :=
  unique_lines h32 LocData.inst loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (fun _ _ => rfl) (by norm_num [LocData.inst]) (by linarith [c_pos]) unit near con

end L16
#print axioms L16.local_unique
