import L15.Statement
import Lines.Main

/-! # 15 lines: numbers for the exact configuration

Cosines of the multiples of 36°, and rational bounds for the cosines and sines of the three latitudes at `c = lo`, `c = hi` and for all `c` in between (generated). -/

namespace L15
open Tammes Lines Real
open scoped RealInnerProductSpace

/-! ## The number `√5` and the angles `π m / 5` -/
theorem r5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- `√x` between rational bounds -/
theorem sqrt_bd {x l u a b : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (_ : 0 ≤ l) (u0 : 0 ≤ u) (hl : l ^ 2 ≤ a) (hu : b ≤ u ^ 2) : l ≤ √x ∧ √x ≤ u :=
  ⟨Real.le_sqrt_of_sq_le (hl.trans h1), (Real.sqrt_le_left u0).mpr (h2.trans hu)⟩

theorem r5_bd : 22360679774997896964091736 / 10 ^ 25 ≤ √5 ∧ √5 ≤ 22360679774997896964091737 / 10 ^ 25 :=
  sqrt_bd le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem p_eq : p = cos (π / 5) := by rw [Real.cos_pi_div_five]; rfl
theorem q_eq : q = cos (2 * π / 5) := by
  have e : 2 * π / 5 = 2 * (π / 5) := by ring
  rw [e, Real.cos_two_mul, Real.cos_pi_div_five]; unfold q; linear_combination (-1 / 8) * r5

/-- `cos (π m / 5)` for `m = 0, ..., 9` -/
noncomputable def cs : ℕ → ℝ | 0 => 1 | 1 => p | 2 => q | 3 => -q | 4 => -p | 5 => -1 | 6 => -p | 7 => -q | 8 => q | _ => p

theorem cos_mod (k : ℤ) : cos (π * k / 5) = cs (k % 10).toNat := by
  have h : cos (π * k / 5) = cos (π * (k % 10 : ℤ) / 5) := by
    have e : (k : ℝ) = (k % 10 : ℤ) + 10 * (k / 10 : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv k 10).symm
    have e' : π * k / 5 = π * (k % 10 : ℤ) / 5 + (k / 10 : ℤ) * (2 * π) := by rw [e]; ring
    rw [e', Real.cos_add_int_mul_two_pi]
  rw [h]
  have r0 := Int.emod_nonneg k (show (10 : ℤ) ≠ 0 by norm_num)
  have r1 := Int.emod_lt_of_pos k (show (0 : ℤ) < 10 by norm_num)
  generalize k % 10 = m at *
  interval_cases m
  · simp [cs]
  · simp [cs, p_eq]
  · rw [show (2 : ℤ).toNat = 2 from rfl]; simp only [cs, q_eq]; congr 1; push_cast; ring
  · rw [show (3 : ℤ).toNat = 3 from rfl]; simp only [cs, q_eq]; rw [← Real.cos_pi_sub]; congr 1; push_cast; ring
  · rw [show (4 : ℤ).toNat = 4 from rfl]; simp only [cs, p_eq]; rw [← Real.cos_pi_sub]; congr 1; push_cast; ring
  · rw [show (5 : ℤ).toNat = 5 from rfl]; simp only [cs]; rw [← Real.cos_pi]; congr 1; push_cast; ring
  · rw [show (6 : ℤ).toNat = 6 from rfl]; simp only [cs, p_eq]; rw [← Real.cos_add_pi]; congr 1; push_cast; ring
  · rw [show (7 : ℤ).toNat = 7 from rfl]; simp only [cs, q_eq]; rw [← Real.cos_add_pi]; congr 1; push_cast; ring
  · rw [show (8 : ℤ).toNat = 8 from rfl]; simp only [cs, q_eq]; rw [← Real.cos_two_pi_sub]; congr 1; push_cast; ring
  · rw [show (9 : ℤ).toNat = 9 from rfl]; simp only [cs, p_eq]; rw [← Real.cos_two_pi_sub]; congr 1; push_cast; ring

/-! ## The latitudes -/
theorem mu_eq : μ = 3 - 4 / 5 * √5 := by
  have h : 0 < 1 + p := by unfold p; positivity
  unfold μ; rw [div_eq_iff h.ne']; unfold p; linear_combination (1 / 5) * r5
theorem u_eq (c : ℝ) : (1 - c) / (1 - q) = (1 - c) * (1 + √5 / 5) := by
  have h : 0 < 1 - q := by unfold q; linarith [r5_bd.2]
  rw [div_eq_iff h.ne']; unfold q; linear_combination (1 - c) / 20 * r5

theorem mul_bd {a b l L k K x y : ℝ} (h1 : l ≤ a) (h2 : a ≤ L) (h3 : k ≤ b) (h4 : b ≤ K) (l0 : 0 ≤ l) (k0 : 0 ≤ k) (hx : x ≤ l * k) (hy : L * K ≤ y) : x ≤ a * b ∧ a * b ≤ y :=
  ⟨hx.trans (mul_le_mul h1 h3 k0 (l0.trans h1)), (mul_le_mul h2 h4 (k0.trans h3) ((l0.trans h1).trans h2)).trans hy⟩

/-- cosines and sines of the three latitudes as square roots -/
noncomputable def ca (c : ℝ) : ℝ := √((1 - c) * (1 + √5 / 5))
noncomputable def sa (c : ℝ) : ℝ := √(1 - (1 - c) * (1 + √5 / 5))
noncomputable def cb (c : ℝ) : ℝ := √((1 + (c * (μ * c) - √(1 - c ^ 2) * √(1 - (μ * c) ^ 2))) / 2)
noncomputable def sb (c : ℝ) : ℝ := √((1 - (c * (μ * c) - √(1 - c ^ 2) * √(1 - (μ * c) ^ 2))) / 2)
noncomputable def cg (c : ℝ) : ℝ := √((1 + (c * (μ * c) + √(1 - c ^ 2) * √(1 - (μ * c) ^ 2))) / 2)
noncomputable def sg (c : ℝ) : ℝ := √((1 - (c * (μ * c) + √(1 - c ^ 2) * √(1 - (μ * c) ^ 2))) / 2)

/-- rational bounds for the six numbers -/
structure Num (c a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : ℝ) : Prop where
  ca : a1 ≤ ca c ∧ ca c ≤ a2
  sa : b1 ≤ sa c ∧ sa c ≤ b2
  cb : c1 ≤ cb c ∧ cb c ≤ c2
  sb : d1 ≤ sb c ∧ sb c ≤ d2
  cg : e1 ≤ cg c ∧ cg c ≤ e2
  sg : f1 ≤ sg c ∧ sg c ≤ f2

theorem num_lo {c : ℝ} (h1 : (786558571135581307000000 / 10 ^ 24) ≤ c) (h2 : c ≤ (786558571135581307000000 / 10 ^ 24)) :
    Num c (555783534926615005074566 / 10 ^ 24) (555783534926615005074568 / 10 ^ 24) (831327048943119688977308 / 10 ^ 24) (831327048943119688977310 / 10 ^ 24) (883604029494247261720076 / 10 ^ 24) (883604029494247261720080 / 10 ^ 24) (468234897312801126078516 / 10 ^ 24) (468234897312801126078522 / 10 ^ 24) (984148713571613088532596 / 10 ^ 24) (984148713571613088532599 / 10 ^ 24) (177345170713326896181606 / 10 ^ 24) (177345170713326896181621 / 10 ^ 24) := by
  obtain ⟨s1, s2⟩ := r5_bd
  have m : (1211145618000168242872661 / 10 ^ 24) ≤ μ ∧ μ ≤ (1211145618000168242872662 / 10 ^ 24) := by rw [mu_eq]; constructor <;> linarith
  have u : (308895337695523881214156 / 10 ^ 24) ≤ (1 - c) * (1 + √5 / 5) ∧ (1 - c) * (1 + √5 / 5) ≤ (308895337695523881214157 / 10 ^ 24) := mul_bd (a := 1 - c) (b := 1 + √5 / 5) (l := (213441428864418693000000 / 10 ^ 24)) (L := (213441428864418693000000 / 10 ^ 24))
    (k := (1447213595499957939281834 / 10 ^ 24)) (K := (1447213595499957939281835 / 10 ^ 24)) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w : (952636966731332916729286 / 10 ^ 24) ≤ μ * c ∧ μ * c ≤ (952636966731332916729288 / 10 ^ 24) := mul_bd m.1 m.2 h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have A : (617515679293370396931319 / 10 ^ 24) ≤ √(1 - c ^ 2) ∧ √(1 - c ^ 2) ≤ (617515679293370396931320 / 10 ^ 24) := sqrt_bd (a := 1 - (786558571135581307000000 / 10 ^ 24) ^ 2) (b := 1 - (786558571135581307000000 / 10 ^ 24) ^ 2) (by gcongr) (by gcongr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have B : (304109864386088768002356 / 10 ^ 24) ≤ √(1 - (μ * c) ^ 2) ∧ √(1 - (μ * c) ^ 2) ≤ (304109864386088768002363 / 10 ^ 24) :=
    sqrt_bd (a := 1 - (952636966731332916729288 / 10 ^ 24) ^ 2) (b := 1 - (952636966731332916729286 / 10 ^ 24) ^ 2) (by have := w.1; have := w.2; gcongr) (by have := w.1; gcongr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have M1 : (749304771363131524953798 / 10 ^ 24) ≤ c * (μ * c) ∧ c * (μ * c) ≤ (749304771363131524953801 / 10 ^ 24) := mul_bd h1 h2 w.1 w.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have M2 : (187792609486190355352924 / 10 ^ 24) ≤ √(1 - c ^ 2) * √(1 - (μ * c) ^ 2) ∧ √(1 - c ^ 2) * √(1 - (μ * c) ^ 2) ≤ (187792609486190355352930 / 10 ^ 24) := mul_bd A.1 A.2 B.1 B.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨sqrt_bd (a := (308895337695523881214156 / 10 ^ 24)) (b := (308895337695523881214157 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (691104662304476118785843 / 10 ^ 24)) (b := (691104662304476118785844 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (780756080938470584800434 / 10 ^ 24)) (b := (780756080938470584800439 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (219243919061529415199561 / 10 ^ 24)) (b := (219243919061529415199566 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (968548690424660940153361 / 10 ^ 24)) (b := (968548690424660940153366 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (31451309575339059846634 / 10 ^ 24)) (b := (31451309575339059846639 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem num_hi {c : ℝ} (h1 : (786558571135581308000000 / 10 ^ 24) ≤ c) (h2 : c ≤ (786558571135581308000000 / 10 ^ 24)) :
    Num c (555783534926615003772607 / 10 ^ 24) (555783534926615003772609 / 10 ^ 24) (831327048943119689847732 / 10 ^ 24) (831327048943119689847734 / 10 ^ 24) (883604029494247263031598 / 10 ^ 24) (883604029494247263031602 / 10 ^ 24) (468234897312801123603548 / 10 ^ 24) (468234897312801123603554 / 10 ^ 24) (984148713571613088323045 / 10 ^ 24) (984148713571613088323048 / 10 ^ 24) (177345170713326897344477 / 10 ^ 24) (177345170713326897344492 / 10 ^ 24) := by
  obtain ⟨s1, s2⟩ := r5_bd
  have m : (1211145618000168242872661 / 10 ^ 24) ≤ μ ∧ μ ≤ (1211145618000168242872662 / 10 ^ 24) := by rw [mu_eq]; constructor <;> linarith
  have u : (308895337695523879766942 / 10 ^ 24) ≤ (1 - c) * (1 + √5 / 5) ∧ (1 - c) * (1 + √5 / 5) ≤ (308895337695523879766943 / 10 ^ 24) := mul_bd (a := 1 - c) (b := 1 + √5 / 5) (l := (213441428864418692000000 / 10 ^ 24)) (L := (213441428864418692000000 / 10 ^ 24))
    (k := (1447213595499957939281834 / 10 ^ 24)) (K := (1447213595499957939281835 / 10 ^ 24)) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w : (952636966731332917940432 / 10 ^ 24) ≤ μ * c ∧ μ * c ≤ (952636966731332917940434 / 10 ^ 24) := mul_bd m.1 m.2 h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have A : (617515679293370395657573 / 10 ^ 24) ≤ √(1 - c ^ 2) ∧ √(1 - c ^ 2) ≤ (617515679293370395657574 / 10 ^ 24) := sqrt_bd (a := 1 - (786558571135581308000000 / 10 ^ 24) ^ 2) (b := 1 - (786558571135581308000000 / 10 ^ 24) ^ 2) (by gcongr) (by gcongr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have B : (304109864386088764208390 / 10 ^ 24) ≤ √(1 - (μ * c) ^ 2) ∧ √(1 - (μ * c) ^ 2) ≤ (304109864386088764208398 / 10 ^ 24) :=
    sqrt_bd (a := 1 - (952636966731332917940434 / 10 ^ 24) ^ 2) (b := 1 - (952636966731332917940432 / 10 ^ 24) ^ 2) (by have := w.1; have := w.2; gcongr) (by have := w.1; gcongr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have M1 : (749304771363131526859073 / 10 ^ 24) ≤ c * (μ * c) ∧ c * (μ * c) ≤ (749304771363131526859075 / 10 ^ 24) := mul_bd h1 h2 w.1 w.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have M2 : (187792609486190352622732 / 10 ^ 24) ≤ √(1 - c ^ 2) * √(1 - (μ * c) ^ 2) ∧ √(1 - c ^ 2) * √(1 - (μ * c) ^ 2) ≤ (187792609486190352622738 / 10 ^ 24) := mul_bd A.1 A.2 B.1 B.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨sqrt_bd (a := (308895337695523879766942 / 10 ^ 24)) (b := (308895337695523879766943 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (691104662304476120233057 / 10 ^ 24)) (b := (691104662304476120233058 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (780756080938470587118167 / 10 ^ 24)) (b := (780756080938470587118172 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (219243919061529412881828 / 10 ^ 24)) (b := (219243919061529412881833 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (968548690424660939740902 / 10 ^ 24)) (b := (968548690424660939740907 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (31451309575339060259093 / 10 ^ 24)) (b := (31451309575339060259098 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem num {c : ℝ} (h1 : (786558571135581307000000 / 10 ^ 24) ≤ c) (h2 : c ≤ (786558571135581308000000 / 10 ^ 24)) :
    Num c (555783534926615003772607 / 10 ^ 24) (555783534926615005074568 / 10 ^ 24) (831327048943119688977308 / 10 ^ 24) (831327048943119689847734 / 10 ^ 24) (883604029494247261720076 / 10 ^ 24) (883604029494247263031602 / 10 ^ 24) (468234897312801123603548 / 10 ^ 24) (468234897312801126078522 / 10 ^ 24) (984148713571613087839054 / 10 ^ 24) (984148713571613089016590 / 10 ^ 24) (177345170713326893495779 / 10 ^ 24) (177345170713326900030319 / 10 ^ 24) := by
  obtain ⟨s1, s2⟩ := r5_bd
  have m : (1211145618000168242872661 / 10 ^ 24) ≤ μ ∧ μ ≤ (1211145618000168242872662 / 10 ^ 24) := by rw [mu_eq]; constructor <;> linarith
  have u : (308895337695523879766942 / 10 ^ 24) ≤ (1 - c) * (1 + √5 / 5) ∧ (1 - c) * (1 + √5 / 5) ≤ (308895337695523881214157 / 10 ^ 24) := mul_bd (a := 1 - c) (b := 1 + √5 / 5) (l := (213441428864418692000000 / 10 ^ 24)) (L := (213441428864418693000000 / 10 ^ 24))
    (k := (1447213595499957939281834 / 10 ^ 24)) (K := (1447213595499957939281835 / 10 ^ 24)) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w : (952636966731332916729286 / 10 ^ 24) ≤ μ * c ∧ μ * c ≤ (952636966731332917940434 / 10 ^ 24) := mul_bd m.1 m.2 h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have A : (617515679293370395657573 / 10 ^ 24) ≤ √(1 - c ^ 2) ∧ √(1 - c ^ 2) ≤ (617515679293370396931320 / 10 ^ 24) := sqrt_bd (a := 1 - (786558571135581308000000 / 10 ^ 24) ^ 2) (b := 1 - (786558571135581307000000 / 10 ^ 24) ^ 2) (by gcongr) (by gcongr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have B : (304109864386088764208390 / 10 ^ 24) ≤ √(1 - (μ * c) ^ 2) ∧ √(1 - (μ * c) ^ 2) ≤ (304109864386088768002363 / 10 ^ 24) :=
    sqrt_bd (a := 1 - (952636966731332917940434 / 10 ^ 24) ^ 2) (b := 1 - (952636966731332916729286 / 10 ^ 24) ^ 2) (by have := w.1; have := w.2; gcongr) (by have := w.1; gcongr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have M1 : (749304771363131524953798 / 10 ^ 24) ≤ c * (μ * c) ∧ c * (μ * c) ≤ (749304771363131526859075 / 10 ^ 24) := mul_bd h1 h2 w.1 w.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have M2 : (187792609486190352622732 / 10 ^ 24) ≤ √(1 - c ^ 2) * √(1 - (μ * c) ^ 2) ∧ √(1 - c ^ 2) * √(1 - (μ * c) ^ 2) ≤ (187792609486190355352930 / 10 ^ 24) := mul_bd A.1 A.2 B.1 B.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨sqrt_bd (a := (308895337695523879766942 / 10 ^ 24)) (b := (308895337695523881214157 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (691104662304476118785843 / 10 ^ 24)) (b := (691104662304476120233058 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (780756080938470584800434 / 10 ^ 24)) (b := (780756080938470587118172 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (219243919061529412881828 / 10 ^ 24)) (b := (219243919061529415199566 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (968548690424660938788265 / 10 ^ 24)) (b := (968548690424660941106003 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sqrt_bd (a := (31451309575339058893997 / 10 ^ 24)) (b := (31451309575339061211735 / 10 ^ 24)) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by linarith [M1.1, M1.2, M2.1, M2.2, u.1, u.2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end L15
