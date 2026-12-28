import Tammes.DegSat

/-! # Two marked vertices

`no_pair`: two different vertices `a, b` of degree `k0` do not occur together. Labels: 0 the two marked vertices, 1 other vertices of degree below 6, 2 other vertices of degree
at least 6; no transfer. Every tile has labels other than `0 0 0`, because its three corners are different. -/

noncomputable section
namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- The sum over the vertices for arbitrary labels, if the tiles that occur satisfy their bounds. -/
theorem TagData.sum_labels {D : TagData} (H : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (l : Fin N → ℕ) (S : D.Sym) (b0 : D.b = 0) (B0 : D.B = 0)
    (ord : ∀ x u y, T.Tri x u y → D.Ord c0 (l x) (l u) (l y)) :
    ∑ v, (2 * Real.pi * (D.w (l v) : ℝ) - (T.nbr v).card * ((D.p (l v) : ℝ) / 2 ^ 16)) ≤ 0 := by
  have r := H.sphere.toRegular
  have M := H.toMetric
  have cv : (0 : ℝ) < 1 - c0 := by linarith
  let X : Fin N → Fin N → ℝ := fun x u => xs c0 (R x u) (g x u)
  have xe {x u} (e : T.edge x u) : 0 ≤ X x u := by
    have := s.2 _ _ (r.ne e)
    rw [M.prd_eq e] at this
    exact div_nonneg (by linarith) cv.le
  have xr {x u} (e : T.edge x u) : X u x = X x u := by simp only [X, xs, M.prd_rev r e]
  have a := M.prices r (fun v => (D.w (l v) : ℝ)) (fun x u => (D.n (l x) (l u) * X x u + D.q (l x) (l u) * X x u ^ 2) / 2) (fun _ _ => 0)
    (fun x _ => (D.p (l x) : ℝ) / 2 ^ 16)
    (fun x u e => by
      have a := xe e
      have b : (0 : ℝ) ≤ D.n (l x) (l u) := by exact_mod_cast S.n0 _ _
      have c : (0 : ℝ) ≤ D.q (l x) (l u) := by exact_mod_cast S.q0 _ _
      positivity)
    (fun x u e => by simp only [xr e, S.n (l u), S.q (l u)]) (fun _ _ _ => by simp) (fun x u y t => by
      have tl := ord x u y t _ _ _ _ (M.tile r s t)
      have e1 := M.R_tri t
      have e2 := (M.R_tri t.rot).trans e1
      unfold TagData.sd at tl
      rw [side_eq, side_eq, side_eq] at tl
      simp only [TagData.bal, b0, B0, neg_zero, ite_self, add_zero] at tl
      simp only [X, e1, e2]
      push_cast at tl
      simp only [zero_mul] at tl
      linarith)
  simpa only [sum_const, nsmul_eq_mul] using a

/-- the rows: labels `i ≤ j ≤ k ≤ 2`, not all 0 -/
def TagData.rows2 (D : TagData) : List Row :=
  [D.ordRow 0 0 1, D.ordRow 0 0 2, D.ordRow 0 1 1, D.ordRow 0 1 2, D.ordRow 0 2 2, D.ordRow 1 1 1, D.ordRow 1 1 2, D.ordRow 1 2 2, D.ordRow 2 2 2]

/-- the inequalities between integers: `m` a lower bound for the vertices that are not marked, of degree at most `K` -/
def TagData.Num2 (D : TagData) (N : ℕ) (lam m : ℤ) (k0 K : ℕ) : Prop :=
  (∀ l < 3, D.w l ≤ 0) ∧ (∀ d ≤ K, 3 ≤ d → (d < 6 → m * 10 ^ 6 ≤ D.st lam 1 d) ∧ (6 ≤ d → m * 10 ^ 6 ≤ D.st lam 2 d)) ∧
    12 * lam * 10 ^ 6 < 2 * D.st lam 0 k0 + (N - 2) * m * 10 ^ 6
instance (D : TagData) (N : ℕ) (lam m : ℤ) (k0 K : ℕ) : Decidable (D.Num2 N lam m k0 K) := by unfold TagData.Num2; infer_instance

theorem TagData.Ord.of_sorted2 {D : TagData} (S : D.Sym) (h : ∀ i j k, i ≤ j → j ≤ k → k ≤ 2 → ¬ k = 0 → D.Ord c0 i j k) {i j k : ℕ} (hi : i ≤ 2) (hj : j ≤ 2)
    (hk : k ≤ 2) (no : ¬ (i = 0 ∧ j = 0 ∧ k = 0)) : D.Ord c0 i j k := by
  rcases le_total i j with a1 | a1 <;> rcases le_total j k with a2 | a2 <;> rcases le_total i k with a3 | a3
  · exact h i j k a1 a2 hk (by omega)
  · exact h i j k a1 a2 hk (by omega)
  · exact ((h i k j a3 a2 hj (by omega)).rot).swap S
  · exact (h k i j a3 a1 hj (by omega)).rot
  · exact ((h j i k a1 a3 hk (by omega)).rot.rot).swap S
  · exact (h j k i a2 a3 hi (by omega)).rot.rot
  · exact (h k j i a2 a1 hi (by omega)).swap S
  · exact (h k j i a2 a1 hi (by omega)).swap S

/-- **Two different vertices of degree `k0` do not occur**, if all degrees are at most `K`. -/
theorem no_pair (D : TagData) (S : D.Sym) (h1 : c0 < 1) (h : ∀ r ∈ D.rows2, Holds c0 r) {lam m : ℤ} {k0 K : ℕ} (num : (D.b = 0 ∧ D.B = 0) ∧ D.Num2 N lam m k0 K)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, (T.nbr v).card ≤ K) {a b : Fin N} (ha : (T.nbr a).card = k0) (hb : (T.nbr b).card = k0) : a = b := by
  classical
  by_contra ab
  obtain ⟨⟨b0, B0⟩, w0, low, tot⟩ := num
  let l : Fin N → ℕ := fun v => if v = a ∨ v = b then 0 else if (T.nbr v).card < 6 then 1 else 2
  have l2 v : l v ≤ 2 := by simp only [l]; split_ifs <;> omega
  have l0 v : l v = 0 → v = a ∨ v = b := by
    intro e; simp only [l] at e; split_ifs at e with c; exact c
  have ords : ∀ i j k, i ≤ j → j ≤ k → k ≤ 2 → ¬ k = 0 → D.Ord c0 i j k := by
    simp only [TagData.rows2, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
    intro i j k hij hjk hk h0
    interval_cases k <;> interval_cases j <;> interval_cases i <;> first | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | exact a7 | exact a8 | exact a9 | omega
  have r := H.sphere.toRegular
  have S0 := TagData.sum_labels H s h1 l S b0 B0 fun x u y t => by
    refine TagData.Ord.of_sorted2 S ords (l2 x) (l2 u) (l2 y) ?_
    rintro ⟨e1, e2, e3⟩
    have n1 := r.ne t.xu
    have n2 := r.ne t.uy
    have n3 := r.ne t.yx
    rcases l0 _ e1 with rfl | rfl <;> rcases l0 _ e2 with rfl | rfl <;> rcases l0 _ e3 with rfl | rfl <;> simp_all
  have dg := H.darts
  let G : Fin N → ℝ := fun v => (m : ℝ) / 2 ^ 16 + ((if v = a then (D.st lam 0 k0 : ℝ) / 10 ^ 6 / 2 ^ 16 - (m : ℝ) / 2 ^ 16 else 0)
    + if v = b then (D.st lam 0 k0 : ℝ) / 10 ^ 6 / 2 ^ 16 - (m : ℝ) / 2 ^ 16 else 0)
  have cs (n : ℤ) : ((n * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = (n : ℝ) / 2 ^ 16 := by push_cast; ring
  have le : ∀ v, G v ≤ 2 * Real.pi * (D.w (l v) : ℝ) - (T.nbr v).card * ((D.p (l v) : ℝ) / 2 ^ 16) + (lam : ℝ) / 2 ^ 16 * (6 - (T.nbr v).card) := by
    intro v
    have q := low _ (deg v) (r.degree v)
    by_cases va : v = a
    · subst va
      have := TagData.st_le (D := D) (lam := lam) (k := (T.nbr v).card) (w0 0 (by norm_num)) le_rfl
      have e : l v = 0 := by simp only [l, true_or, if_true]
      rw [e]; simp only [G, ab, if_true, if_false, ← ha]; linarith
    by_cases vb : v = b
    · subst vb
      have := TagData.st_le (D := D) (lam := lam) (k := (T.nbr v).card) (w0 0 (by norm_num)) le_rfl
      have e : l v = 0 := by simp only [l, or_true, if_true]
      rw [e]; simp only [G, va, if_true, if_false, ← hb]; linarith
    by_cases h6 : (T.nbr v).card < 6
    · have := TagData.st_le (D := D) (w0 1 (by norm_num)) (q.1 h6)
      rw [cs] at this
      have e : l v = 1 := by simp only [l, va, vb, or_self, if_false, h6, if_true]
      rw [e]; simp only [G, va, vb, if_false]; linarith
    · have := TagData.st_le (D := D) (w0 2 (by norm_num)) (q.2 (not_lt.mp h6))
      rw [cs] at this
      have e : l v = 2 := by simp only [l, va, vb, or_self, if_false, h6]
      rw [e]; simp only [G, va, vb, if_false]; linarith
  have b' : ∑ v, (lam : ℝ) / 2 ^ 16 * (6 - ((T.nbr v).card : ℝ)) = 12 * ((lam : ℝ) / 2 ^ 16) := by
    rw [← mul_sum, sum_sub_distrib, dg]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have q := sum_le_sum fun v (_ : v ∈ univ) => le v
  simp only [sum_add_distrib, b'] at q
  simp only [G, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true] at q
  have t : (12 : ℝ) * lam * 10 ^ 6 < 2 * D.st lam 0 k0 + (N - 2) * m * 10 ^ 6 := by exact_mod_cast tot
  have t' := div_lt_div_of_pos_right (div_lt_div_of_pos_right t (by norm_num : (0 : ℝ) < 10 ^ 6)) (by norm_num : (0 : ℝ) < 2 ^ 16)
  have e1 : (12 : ℝ) * lam * 10 ^ 6 / 10 ^ 6 / 2 ^ 16 = 12 * (lam / 2 ^ 16) := by ring
  have e2 : (2 * (D.st lam 0 k0 : ℝ) + (N - 2) * m * 10 ^ 6) / 10 ^ 6 / 2 ^ 16 = 2 * ((D.st lam 0 k0 : ℝ) / 10 ^ 6 / 2 ^ 16) + (N - 2) * (m / 2 ^ 16) := by ring
  rw [e1, e2] at t'
  linarith

end Tammes
