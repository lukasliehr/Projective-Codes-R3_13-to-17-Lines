import L15.Num
import Lines.Main

/-! # 15 lines: the exact configuration

`conf c i = point (latitude of the ring) (π e i / 5)` with an integer `e i`, so an inner product is `C r C s cos (π m / 5) + S r S s`: `C`, `S` are the cosines and sines of the three latitudes,
`r`, `s` the rings and `m` the difference of the `e i` modulo 10. Only a few values occur. Contacts are identities that follow from the equation for `c`; everything else is compared numerically. -/

namespace L15
open Tammes Lines Real
open scoped RealInnerProductSpace

/-! ## The latitudes -/
theorem cos_lat {c a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : ℝ} (N : Num c a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2) (hc : 0 < c) (hc1 : c ≤ 1) (hm : 0 < μ * c) (hm1 : μ * c ≤ 1) (hle : c ≤ μ * c)
    (a0 : a2 ≤ 1) (u0 : 0 ≤ (1 - c) * (1 + √5 / 5)) :
    cos (α c) = ca c ∧ sin (α c) = sa c ∧ cos (β c) = cb c ∧ sin (β c) = sb c ∧ cos (γ c) = cg c ∧ sin (γ c) = sg c := by
  have d0 := Real.arccos_nonneg c
  have e0 := Real.arccos_nonneg (μ * c)
  have d1 : arccos c ≤ π / 2 := Real.arccos_le_pi_div_two.mpr hc.le
  have e1 : arccos (μ * c) ≤ π / 2 := Real.arccos_le_pi_div_two.mpr hm.le
  have de : arccos (μ * c) ≤ arccos c := Real.arccos_le_arccos hle
  have pi := Real.pi_pos
  have ka : cos (arccos c + arccos (μ * c)) = c * (μ * c) - √(1 - c ^ 2) * √(1 - (μ * c) ^ 2) := by
    rw [Real.cos_add, Real.cos_arccos (by linarith) hc1, Real.cos_arccos (by linarith) hm1, Real.sin_arccos, Real.sin_arccos]
  have ks : cos (arccos c - arccos (μ * c)) = c * (μ * c) + √(1 - c ^ 2) * √(1 - (μ * c) ^ 2) := by
    rw [Real.cos_sub, Real.cos_arccos (by linarith) hc1, Real.cos_arccos (by linarith) hm1, Real.sin_arccos, Real.sin_arccos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := N.ca.2.trans a0
    unfold ca at h ⊢
    unfold α; rw [u_eq, Real.cos_arccos (by linarith [Real.sqrt_nonneg ((1 - c) * (1 + √5 / 5))]) h]
  · unfold α sa; rw [u_eq, Real.sin_arccos, Real.sq_sqrt u0]
  · unfold β cb; rw [Real.cos_half (by linarith) (by linarith), ka]
  · unfold β sb; rw [Real.sin_half_eq_sqrt (by linarith) (by linarith), ka]
  · unfold γ cg; rw [Real.cos_half (by linarith) (by linarith), ks]
  · unfold γ sg; rw [Real.sin_half_eq_sqrt (by linarith) (by linarith), ks]

theorem lat {c : ℝ} (h1 : 786558571135581307 / 10 ^ 18 ≤ c) (h2 : c ≤ 786558571135581308 / 10 ^ 18) :
    cos (α c) = ca c ∧ sin (α c) = sa c ∧ cos (β c) = cb c ∧ sin (β c) = sb c ∧ cos (γ c) = cg c ∧ sin (γ c) = sg c := by
  have m1 : (1.2 : ℝ) ≤ μ ∧ μ ≤ 1.22 := by rw [mu_eq]; constructor <;> linarith [r5_bd.1, r5_bd.2]
  have h1' : (0.78 : ℝ) ≤ c := le_trans (by norm_num) h1
  have h2' : c ≤ 0.79 := h2.trans (by norm_num)
  refine cos_lat (num (le_trans (by norm_num) h1) (h2.trans (by norm_num))) (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) (by norm_num) ?_
  exact mul_nonneg (by linarith) (by positivity)

/-- **The equation for `c` has a root in the interval.** -/
theorem exists_root : ∃ c, Root c := by
  let f : ℝ → ℝ := fun c => p * ca c * cb c + sa c * sb c - c
  have cont : Continuous f := by
    show Continuous fun c => p * ca c * cb c + sa c * sb c - c
    unfold ca cb sa sb
    fun_prop
  obtain ⟨s1, s2⟩ := r5_bd
  have pl : 809016994374947424102 / 10 ^ 21 ≤ p := by unfold p; linarith
  have pu : p ≤ 809016994374947424103 / 10 ^ 21 := by unfold p; linarith
  have key : ∀ {a b c' d c a2 b2 c2 d2 : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c' → 0 ≤ d → a ≤ ca c → b ≤ cb c → c' ≤ sa c → d ≤ sb c → ca c ≤ a2 → cb c ≤ b2 → sa c ≤ c2 → sb c ≤ d2 →
      809016994374947424102 / 10 ^ 21 * a * b + c' * d - c ≤ f c ∧ f c ≤ 809016994374947424103 / 10 ^ 21 * a2 * b2 + c2 * d2 - c := by
    intro a b c' d c a2 b2 c2 d2 a0 b0 c0 d0 h1 h2 h3 h4 h5 h6 h7 h8
    have A := mul_le_mul (mul_le_mul pl h1 a0 (by linarith)) h2 b0 (mul_nonneg (by linarith) (a0.trans h1))
    have B := mul_le_mul h3 h4 d0 (c0.trans h3)
    have A' := mul_le_mul (mul_le_mul pu h5 (a0.trans h1) (by norm_num)) h6 (b0.trans h2) (mul_nonneg (by norm_num) ((a0.trans h1).trans h5))
    have B' := mul_le_mul h7 h8 (d0.trans h4) ((c0.trans h3).trans h7)
    constructor <;> simp only [f] <;> linarith
  have lo := num_lo (c := 786558571135581307 / 10 ^ 18) (by norm_num) (by norm_num)
  have hi := num_hi (c := 786558571135581308 / 10 ^ 18) (by norm_num) (by norm_num)
  have flo : 0 < f (786558571135581307 / 10 ^ 18) :=
    lt_of_lt_of_le (by norm_num) (key (by norm_num) (by norm_num) (by norm_num) (by norm_num) lo.ca.1 lo.cb.1 lo.sa.1 lo.sb.1 lo.ca.2 lo.cb.2 lo.sa.2 lo.sb.2).1
  have fhi : f (786558571135581308 / 10 ^ 18) < 0 :=
    lt_of_le_of_lt (key (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi.ca.1 hi.cb.1 hi.sa.1 hi.sb.1 hi.ca.2 hi.cb.2 hi.sa.2 hi.sb.2).2 (by norm_num)
  obtain ⟨c, ⟨h1, h2⟩, e⟩ := intermediate_value_Icc' (show (786558571135581307 / 10 ^ 18 : ℝ) ≤ 786558571135581308 / 10 ^ 18 by norm_num) cont.continuousOn ⟨fhi.le, flo.le⟩
  obtain ⟨a1, a2, a3, a4, _, _⟩ := lat h1 h2
  refine ⟨c, lt_of_le_of_ne h1 fun q => ?_, lt_of_le_of_ne h2 fun q => ?_, ?_⟩
  · rw [← q] at e; exact flo.ne' e
  · rw [q] at e; exact fhi.ne e
  · rw [a1, a2, a3, a4]; exact sub_eq_zero.mp e

/-! ## The inner products -/
/-- the pentagon of a line -/
def rg (i : Fin 15) : ℕ := if i.1 < 5 then 0 else if i.1 < 10 then 1 else 2
/-- the longitude is `π (e i) / 5` -/
def e (i : Fin 15) : ℤ := if 5 ≤ i.1 ∧ i.1 < 10 then 2 * i + 1 else 2 * i
noncomputable def C (c : ℝ) : ℕ → ℝ | 0 => ca c | 1 => cb c | _ => cg c
noncomputable def S (c : ℝ) : ℕ → ℝ | 0 => sa c | 1 => sb c | _ => sg c
noncomputable def lt (c : ℝ) : ℕ → ℝ | 0 => α c | 1 => β c | _ => γ c

theorem conf_eq (c : ℝ) (i : Fin 15) : conf c i = point (lt c (rg i)) (π * e i / 5) := by
  unfold conf rg e
  have l1 : (i < 5) ↔ i.1 < 5 := Iff.rfl
  have l2 : (i < 10) ↔ i.1 < 10 := Iff.rfl
  by_cases h1 : i.1 < 5
  · have h3 : ¬ (5 ≤ i.1 ∧ i.1 < 10) := by omega
    rw [if_pos (l1.mpr h1), if_pos h1, if_neg h3]; simp only [lt]; congr 1; push_cast; ring
  · by_cases h2 : i.1 < 10
    · rw [if_neg (l1.not.mpr h1), if_neg h1, if_pos (l2.mpr h2), if_pos h2, if_pos ⟨by omega, h2⟩]; simp only [lt]; congr 1; push_cast; ring
    · have h3 : ¬ (5 ≤ i.1 ∧ i.1 < 10) := by omega
      rw [if_neg (l1.not.mpr h1), if_neg h1, if_neg (l2.not.mpr h2), if_neg h2, if_neg h3]; simp only [lt]; congr 1; push_cast; ring

theorem point_inner (t u s w : ℝ) : ⟪point t u, point s w⟫ = cos t * cos s * cos (u - w) + sin t * sin s := by
  rw [PiLp.inner_apply]
  simp only [point, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Real.cos_sub]
  simp; ring

variable {c : ℝ}
theorem lat_r (R : Root c) (r : ℕ) : cos (lt c r) = C c r ∧ sin (lt c r) = S c r := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := lat R.lo.le R.hi.le
  unfold lt C S
  split
  · exact ⟨a1, a2⟩
  · exact ⟨a3, a4⟩
  · exact ⟨a5, a6⟩

/-- the difference of the longitudes in units of `36°` -/
def df (i j : Fin 15) : ℕ := ((e i - e j) % 10).toNat

theorem inner_eq (R : Root c) (i j : Fin 15) : ⟪conf c i, conf c j⟫ = C c (rg i) * C c (rg j) * cs (df i j) + S c (rg i) * S c (rg j) := by
  rw [conf_eq, conf_eq, point_inner, (lat_r R _).1, (lat_r R _).1, (lat_r R _).2, (lat_r R _).2, df, ← cos_mod]
  congr 3; push_cast; ring

end L15
