import L15.Exact
import L15.Loc

/-! # 15 lines: `conf c` is the reference configuration of the local certificate

`Root.isX`: the coordinates agree with the table up to `10⁻¹¹`, and the inner products on the 60 pairs of labels in the list of contacts are exactly `c`. -/

namespace L15
open Tammes Lines Real
open scoped RealInnerProductSpace

variable {c : ℝ}

/-! ## The contacts -/
theorem ca_sq (R : Root c) : ca c ^ 2 = (1 - c) * (1 + √5 / 5) ∧ sa c ^ 2 = 1 - (1 - c) * (1 + √5 / 5) := by
  have N := num (le_trans (by norm_num) R.lo.le) (R.hi.le.trans (by norm_num))
  have a := N.ca.1
  have b := N.sa.1
  unfold ca at a ⊢; unfold sa at b ⊢
  constructor
  · exact Real.sq_sqrt (Real.sqrt_pos.mp (lt_of_lt_of_le (by norm_num) a)).le
  · exact Real.sq_sqrt (Real.sqrt_pos.mp (lt_of_lt_of_le (by norm_num) b)).le

theorem con00 (R : Root c) : ca c * ca c * q + sa c * sa c = c := by
  obtain ⟨a, b⟩ := ca_sq R
  have : ca c * ca c * q + sa c * sa c = ca c ^ 2 * q + sa c ^ 2 := by ring
  rw [this, a, b]; unfold q; linear_combination (1 - c) / 20 * r5
theorem con01 (R : Root c) : ca c * cb c * p + sa c * sb c = c := by
  obtain ⟨a1, a2, a3, a4, _, _⟩ := lat R.lo.le R.hi.le
  rw [← a1, ← a2, ← a3, ← a4]; linear_combination R.eq

/-- the products of the latitudes of the second and the third pentagon -/
theorem half_prod (R : Root c) : cb c * cg c = (c + μ * c) / 2 ∧ sb c * sg c = (μ * c - c) / 2 := by
  obtain ⟨_, _, a3, a4, a5, a6⟩ := lat R.lo.le R.hi.le
  have m1 : (1.2 : ℝ) ≤ μ ∧ μ ≤ 1.22 := by rw [mu_eq]; constructor <;> linarith [r5_bd.1, r5_bd.2]
  have h1 : (0.78 : ℝ) ≤ c := le_trans (by norm_num) R.lo.le
  have h2 : c ≤ 0.79 := R.hi.le.trans (by norm_num)
  have e1 : cos (β c + γ c) = c := by rw [show β c + γ c = arccos c by unfold β γ; ring]; exact Real.cos_arccos (by linarith) (by linarith)
  have e2 : cos (β c - γ c) = μ * c := by rw [show β c - γ c = arccos (μ * c) by unfold β γ; ring]; exact Real.cos_arccos (by nlinarith) (by nlinarith)
  rw [Real.cos_add] at e1; rw [Real.cos_sub] at e2
  rw [← a3, ← a4, ← a5, ← a6]; constructor <;> linarith
theorem con12 (R : Root c) : cb c * cg c * p + sb c * sg c = c := by
  rw [(half_prod R).1, (half_prod R).2, mu_eq]; unfold p; linear_combination (-c / 10) * r5
theorem con12' (R : Root c) : cb c * cg c * -1 + sb c * sg c = -c := by rw [(half_prod R).1, (half_prod R).2]; ring

/-- the kinds of contacts: the two rings, the difference of the longitudes, and whether an antipode is taken -/
def kd (i j : Fin 30) : Bool :=
  let a := lineOf h30 i; let b := lineOf h30 j
  (decide (i.1 < 15) == decide (j.1 < 15) && ((rg a, rg b, df a b) ∈ [(0, 0, 2), (0, 0, 8), (0, 1, 1), (0, 1, 9), (1, 0, 1), (1, 0, 9), (1, 2, 1), (1, 2, 9), (2, 1, 1), (2, 1, 9)] : Bool)) ||
    (decide (i.1 < 15) != decide (j.1 < 15) && ((rg a, rg b, df a b) ∈ [(1, 2, 5), (2, 1, 5)] : Bool))
theorem kd_all : ∀ i j : Fin 30, ((i : ℕ), (j : ℕ)) ∈ cont → kd i j = true := by decide +kernel

theorem sg_eq {i j : Fin 30} (h : (decide (i.1 < 15) == decide (j.1 < 15)) = true) : signOf 15 i * signOf 15 j = 1 := by
  unfold signOf; by_cases a : i.1 < 15 <;> by_cases b : j.1 < 15 <;> simp [a, b] at h ⊢
theorem sg_ne {i j : Fin 30} (h : (decide (i.1 < 15) != decide (j.1 < 15)) = true) : signOf 15 i * signOf 15 j = -1 := by
  unfold signOf; by_cases a : i.1 < 15 <;> by_cases b : j.1 < 15 <;> simp [a, b] at h ⊢

theorem con (R : Root c) (i j : Fin 30) (m : ((i : ℕ), (j : ℕ)) ∈ cont) : ⟪lift h30 (conf c) i, lift h30 (conf c) j⟫ = c := by
  have k := kd_all i j m
  rw [lift_eq, lift_eq, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inner_eq R]
  simp only [kd, Bool.or_eq_true, Bool.and_eq_true] at k
  have c1 := con00 R; have c2 := con01 R; have c3 := con12 R; have c4 := con12' R
  rcases k with ⟨s, k⟩ | ⟨s, k⟩
  · rw [sg_eq s, one_mul]
    simp only [decide_eq_true_eq, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k
    rcases k with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;>
      (rw [x, y, z]; simp only [C, S, cs]; linarith)
  · rw [sg_ne s]
    simp only [decide_eq_true_eq, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k
    rcases k with ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> (rw [x, y, z]; simp only [C, S, cs]; linarith)

/-! ## The coordinates -/
/-- `sin (π m / 5)` for `m = 0, ..., 9` -/
noncomputable def sn : ℕ → ℝ | 0 => 0 | 1 => √(1 - p ^ 2) | 2 => √(1 - q ^ 2) | 3 => √(1 - q ^ 2) | 4 => √(1 - p ^ 2) | 5 => 0 | 6 => -√(1 - p ^ 2) | 7 => -√(1 - q ^ 2) | 8 => -√(1 - q ^ 2) | _ => -√(1 - p ^ 2)

theorem sin_mod (k : ℤ) : sin (π * k / 5) = sn (k % 10).toNat := by
  have h : sin (π * k / 5) = sin (π * (k % 10 : ℤ) / 5) := by
    have e : (k : ℝ) = (k % 10 : ℤ) + 10 * (k / 10 : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv k 10).symm
    have e' : π * k / 5 = π * (k % 10 : ℤ) / 5 + (k / 10 : ℤ) * (2 * π) := by rw [e]; ring
    rw [e', Real.sin_add_int_mul_two_pi]
  rw [h]
  have r0 := Int.emod_nonneg k (show (10 : ℤ) ≠ 0 by norm_num)
  have r1 := Int.emod_lt_of_pos k (show (0 : ℤ) < 10 by norm_num)
  have pi := Real.pi_pos
  have S1 : √(1 - p ^ 2) = sin (π / 5) := by rw [p_eq, ← Real.sin_sq_add_cos_sq (π / 5), add_sub_cancel_right]; exact Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have S2 : √(1 - q ^ 2) = sin (2 * π / 5) := by rw [q_eq, ← Real.sin_sq_add_cos_sq (2 * π / 5), add_sub_cancel_right]; exact Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  generalize k % 10 = m at *
  interval_cases m
  · simp [sn]
  · rw [show (1 : ℤ).toNat = 1 from rfl]; simp only [sn, S1]; congr 1; push_cast; ring
  · rw [show (2 : ℤ).toNat = 2 from rfl]; simp only [sn, S2]; congr 1; push_cast; ring
  · rw [show (3 : ℤ).toNat = 3 from rfl]; simp only [sn, S2]; rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  · rw [show (4 : ℤ).toNat = 4 from rfl]; simp only [sn, S1]; rw [← Real.sin_pi_sub]; congr 1; push_cast; ring
  · rw [show (5 : ℤ).toNat = 5 from rfl]; simp only [sn]; rw [← Real.sin_pi]; congr 1; push_cast; ring
  · rw [show (6 : ℤ).toNat = 6 from rfl]; simp only [sn, S1]; rw [← Real.sin_add_pi]; congr 1; push_cast; ring
  · rw [show (7 : ℤ).toNat = 7 from rfl]; simp only [sn, S2]; rw [← Real.sin_add_pi]; congr 1; push_cast; ring
  · rw [show (8 : ℤ).toNat = 8 from rfl]; simp only [sn, S2]; rw [← Real.sin_neg, ← Real.sin_add_two_pi (-(2 * π / 5))]; congr 1; push_cast; ring
  · rw [show (9 : ℤ).toNat = 9 from rfl]; simp only [sn, S1]; rw [← Real.sin_neg, ← Real.sin_add_two_pi (-(π / 5))]; congr 1; push_cast; ring

/-- tables of the factors, unit `10⁻¹⁶` -/
def tC : ℕ → ℤ | 0 => 5557835349266150 | 1 => 8836040294942473 | _ => 9841487135716131
def tS : ℕ → ℤ | 0 => 8313270489431197 | 1 => 4682348973128011 | _ => 1773451707133269
def tc : ℕ → ℤ | 0 => 10 ^ 16 | 1 => 8090169943749474 | 2 => 3090169943749474 | 3 => -3090169943749474 | 4 => -8090169943749474 | 5 => -10 ^ 16 | 6 => -8090169943749474 | 7 => -3090169943749474 | 8 => 3090169943749474 | _ => 8090169943749474
def ts : ℕ → ℤ | 0 => 0 | 1 => 5877852522924731 | 2 => 9510565162951536 | 3 => 9510565162951536 | 4 => 5877852522924731 | 5 => 0 | 6 => -5877852522924731 | 7 => -9510565162951536 | 8 => -9510565162951536 | _ => -5877852522924731

theorem tC_ok (R : Root c) (r : ℕ) : |C c r - tC r / 10 ^ 16| ≤ 1 / 10 ^ 16 := by
  have N := num (le_trans (by norm_num) R.lo.le) (R.hi.le.trans (by norm_num))
  obtain ⟨⟨a1, a2⟩, _, ⟨b1, b2⟩, _, ⟨c1, c2⟩, _⟩ := N
  unfold C tC; split <;> (rw [abs_le]; constructor <;> push_cast <;> linarith)
theorem tS_ok (R : Root c) (r : ℕ) : |S c r - tS r / 10 ^ 16| ≤ 1 / 10 ^ 16 := by
  have N := num (le_trans (by norm_num) R.lo.le) (R.hi.le.trans (by norm_num))
  obtain ⟨_, ⟨a1, a2⟩, _, ⟨b1, b2⟩, _, ⟨c1, c2⟩⟩ := N
  unfold S tS; split <;> (rw [abs_le]; constructor <;> push_cast <;> linarith)
theorem tc_ok (m : ℕ) : |cs m - tc m / 10 ^ 16| ≤ 1 / 10 ^ 16 := by
  obtain ⟨s1, s2⟩ := r5_bd
  unfold cs tc p q; split <;> (rw [abs_le]; constructor <;> push_cast <;> linarith)
theorem ts_ok (m : ℕ) : |sn m - ts m / 10 ^ 16| ≤ 1 / 10 ^ 16 := by
  obtain ⟨s1, s2⟩ := r5_bd
  have e1 : 1 - p ^ 2 = (5 - √5) / 8 := by unfold p; linear_combination (-1 / 16) * r5
  have e2 : 1 - q ^ 2 = (5 + √5) / 8 := by unfold q; linear_combination (-1 / 16) * r5
  have A : ((5877852522924731 - 1) / 10 ^ 16 : ℝ) ≤ √(1 - p ^ 2) ∧ √(1 - p ^ 2) ≤ (5877852522924731 + 1) / 10 ^ 16 := by
    rw [e1]; exact sqrt_bd (a := (5 - 22360679774997896964091737 / 10 ^ 25) / 8) (b := (5 - 22360679774997896964091736 / 10 ^ 25) / 8) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have B : ((9510565162951536 - 1) / 10 ^ 16 : ℝ) ≤ √(1 - q ^ 2) ∧ √(1 - q ^ 2) ≤ (9510565162951536 + 1) / 10 ^ 16 := by
    rw [e2]; exact sqrt_bd (a := (5 + 22360679774997896964091736 / 10 ^ 25) / 8) (b := (5 + 22360679774997896964091737 / 10 ^ 25) / 8) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A1, A2⟩ := A; obtain ⟨B1, B2⟩ := B
  unfold sn ts; split <;> (rw [abs_le]; constructor <;> push_cast <;> linarith)

/-- the coordinates in units of `10⁻³²` -/
def pr (i : Fin 15) : ℕ → ℤ | 0 => tC (rg i) * tc (e i % 10).toNat | 1 => tC (rg i) * ts (e i % 10).toNat | _ => tS (rg i) * 10 ^ 16
/-- the table agrees with these products -/
theorem tab_ok : ∀ (i : Fin 30) (m : Fin 3), |(if i.1 < 15 then 1 else -1) * pr (lineOf h30 i) m - Loc.K.co tab i m * 10 ^ 20| ≤ 10 ^ 20 := by decide +kernel

theorem mul_close {x y : ℝ} {a b : ℤ} (hx : |x - a / 10 ^ 16| ≤ 1 / 10 ^ 16) (hy : |y - b / 10 ^ 16| ≤ 1 / 10 ^ 16) (ha : |(a : ℝ)| ≤ 10 ^ 16) (y1 : |y| ≤ 1) :
    |x * y - (a * b : ℤ) / 10 ^ 32| ≤ 1 / 10 ^ 15 := by
  have e : x * y - (a * b : ℤ) / 10 ^ 32 = (x - a / 10 ^ 16) * y + a / 10 ^ 16 * (y - b / 10 ^ 16) := by push_cast; ring
  have a' : |(a : ℝ) / 10 ^ 16| ≤ 1 := by rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 10 ^ 16), div_le_one (by positivity)]; exact ha
  rw [e]
  calc _ ≤ |x - a / 10 ^ 16| * |y| + |(a : ℝ) / 10 ^ 16| * |y - b / 10 ^ 16| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 / 10 ^ 16 * 1 + 1 * (1 / 10 ^ 16) := by gcongr
    _ ≤ _ := by norm_num

theorem tC_le (r : ℕ) : |(tC r : ℝ)| ≤ 10 ^ 16 := by unfold tC; split <;> norm_num
theorem tS_le (r : ℕ) : |(tS r : ℝ)| ≤ 10 ^ 16 := by unfold tS; split <;> norm_num

theorem conf_close (R : Root c) (i : Fin 15) (m : Fin 3) : |conf c i m - (pr i m : ℝ) / 10 ^ 32| ≤ 1 / 10 ^ 15 := by
  have c1 : |cs (e i % 10).toNat| ≤ 1 := by rw [← cos_mod]; exact Real.abs_cos_le_one _
  have s1 : |sn (e i % 10).toNat| ≤ 1 := by rw [← sin_mod]; exact Real.abs_sin_le_one _
  rw [conf_eq]
  fin_cases m
  · have := mul_close (tC_ok R (rg i)) (tc_ok (e i % 10).toNat) (tC_le _) c1
    simpa [point, pr, (lat_r R _).1, cos_mod] using this
  · have := mul_close (tC_ok R (rg i)) (ts_ok (e i % 10).toNat) (tC_le _) s1
    simpa [point, pr, (lat_r R _).1, sin_mod] using this
  · have := mul_close (x := S c (rg i)) (y := 1) (b := 10 ^ 16) (tS_ok R (rg i)) (by norm_num) (tS_le _) (by norm_num)
    simpa [point, pr, (lat_r R _).2] using this

theorem near (R : Root c) : Loc.K.NearT tab (lift h30 (conf c)) := by
  intro i m
  have t := tab_ok i m
  have k := conf_close R (lineOf h30 i) m
  have s : signOf 15 i = ((if i.1 < 15 then 1 else -1 : ℤ) : ℝ) := by unfold signOf; split <;> norm_num
  have s1 : |signOf 15 i| = 1 := by unfold signOf; split <;> norm_num
  rw [lift_eq]
  show |signOf 15 i * conf c (lineOf h30 i) m - _| ≤ _
  have t' : |signOf 15 i * pr (lineOf h30 i) m - (Loc.K.co tab i m : ℝ) * 10 ^ 20| ≤ 10 ^ 20 := by rw [s]; exact_mod_cast t
  have e1 : signOf 15 i * conf c (lineOf h30 i) m - (Loc.K.co tab i m : ℝ) / 10 ^ 12
      = signOf 15 i * (conf c (lineOf h30 i) m - (pr (lineOf h30 i) m : ℝ) / 10 ^ 32) + (signOf 15 i * pr (lineOf h30 i) m - (Loc.K.co tab i m : ℝ) * 10 ^ 20) / 10 ^ 32 := by ring
  rw [e1]
  calc _ ≤ |signOf 15 i| * |conf c (lineOf h30 i) m - (pr (lineOf h30 i) m : ℝ) / 10 ^ 32| + |signOf 15 i * pr (lineOf h30 i) m - (Loc.K.co tab i m : ℝ) * 10 ^ 20| / 10 ^ 32 := by
        rw [← abs_mul, ← abs_of_pos (by positivity : (0:ℝ) < 10 ^ 32), ← abs_div, abs_of_pos (by positivity : (0:ℝ) < 10 ^ 32)]; exact abs_add_le _ _
    _ ≤ 1 * (1 / 10 ^ 15) + 10 ^ 20 / 10 ^ 32 := by rw [s1]; gcongr
    _ ≤ _ := by norm_num

theorem unit (i : Fin 15) : ‖conf c i‖ = 1 := by
  have h : ‖conf c i‖ ^ 2 = 1 := by
    rw [conf_eq, ← real_inner_self_eq_norm_sq, point_inner, sub_self, Real.cos_zero, mul_one, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- **The configuration of the theorem is the reference of the local certificate.** -/
theorem Root.isX (R : Root c) : IsX c (conf c) where
  lo := le_trans (by norm_num) R.lo.le
  hi := R.hi.le.trans (by norm_num)
  sph := unit
  near := near R
  con := con R

/-- The theorem for 15 lines, when every set of 15 lines with coherence at most `c` is congruent to the best configuration. -/
theorem lines15_of_unique (H : ∀ (c : ℝ) (X : Fin 15 → V), IsX c X → ∀ Y : Fin 15 → V, SepL c Y → CongruentL Y X) : Lines15 := by
  obtain ⟨c, R⟩ := exists_root
  exact ⟨c, R, R.isX.sepc, R.isX.card, H c _ R.isX⟩

end L15
#print axioms L15.lines15_of_unique
