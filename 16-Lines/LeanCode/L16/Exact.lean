import L16.Statement
import Lines.Main

/-! # 16 lines: the exact configuration

The coordinates of `X i` are `s i * (p + q √5) / 2` with integers `p, q` (table `P`), so every inner product is `s i * s j * (g₁ + g₂ √5) / 4` with integers (`G`), and there are only a few values. -/

namespace L16
open Tammes Lines
open scoped RealInnerProductSpace

theorem r5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem r5' : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
theorem r5_lo : 2.236 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
theorem r5_hi : √5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem phi_inv : φ⁻¹ = (-1 + √5) / 2 := inv_eq_of_mul_eq_one_right (by unfold φ; linear_combination (1 / 4) * r5)

theorem a_sq : a ^ 2 = (5 - √5) / 10 := by
  have e : 1 + φ ^ 2 = (5 + √5) / 2 := by unfold φ; nlinarith [r5']
  have p : 0 < (5 + √5) / 2 := by linarith [r5_lo]
  rw [a, div_pow, one_pow, Real.sq_sqrt (by rw [e]; exact p.le), e, div_eq_iff p.ne']
  nlinarith [r5']
theorem b_sq : b ^ 2 = 1 / 3 := by rw [b, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
theorem a_pos : 0 < a := by unfold a; positivity
theorem b_pos : 0 < b := by unfold b; positivity
theorem c_pos : 0 < c := by unfold c; positivity
theorem c_sq : c ^ 2 = (5 + 2 * √5) / 15 := Real.sq_sqrt (by positivity)

/-- the length factor -/
noncomputable def s (i : Fin 16) : ℝ := if i < 6 then a else b

/-- twice the coordinates, `(p, q)` for `p + q √5` -/
def P : Fin 16 → Fin 3 → ℤ × ℤ := ![
  ![(0, 0), (2, 0), (1, 1)], ![(1, 1), (0, 0), (2, 0)], ![(2, 0), (1, 1), (0, 0)], ![(0, 0), (2, 0), (-1, -1)], ![(-1, -1), (0, 0), (2, 0)], ![(2, 0), (-1, -1), (0, 0)],
  ![(2, 0), (2, 0), (2, 0)], ![(2, 0), (2, 0), (-2, 0)], ![(2, 0), (-2, 0), (2, 0)], ![(2, 0), (-2, 0), (-2, 0)],
  ![(0, 0), (1, 1), (-1, 1)], ![(-1, 1), (0, 0), (1, 1)], ![(1, 1), (-1, 1), (0, 0)], ![(0, 0), (1, 1), (1, -1)], ![(1, -1), (0, 0), (1, 1)], ![(1, 1), (1, -1), (0, 0)]]

theorem coord (i : Fin 16) (m : Fin 3) : X i m = s i * (((P i m).1 + (P i m).2 * √5) / 2) := by
  fin_cases i <;> fin_cases m <;> simp [X, s, P, phi_inv] <;> (try unfold φ) <;> (try left) <;> ring

/-- four times the inner products without the length factors -/
def G (i j : Fin 16) : ℤ × ℤ := ∑ m, ((P i m).1 * (P j m).1 + 5 * ((P i m).2 * (P j m).2), (P i m).1 * (P j m).2 + (P i m).2 * (P j m).1)

theorem inner_eq (i j : Fin 16) : ⟪X i, X j⟫ = s i * s j * (((G i j).1 + (G i j).2 * √5) / 4) := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, G, RCLike.inner_apply, conj_trivial, coord, Prod.fst_add, Prod.snd_add]
  push_cast
  linear_combination (s i * s j / 4 * ((P i 0).2 * (P j 0).2 + (P i 1).2 * (P j 1).2 + (P i 2).2 * (P j 2).2)) * r5

/-- the kinds of pairs: `0` a contact, `1` two old lines, `2` a vertex and a distant face, `3` two faces with product `√5 / 3`, `4` two faces with product `1 / 3`, `5` equal -/
def kind (i j : Fin 16) : ℕ :=
  if i = j then 5 else if i < 6 then (if j < 6 then 1 else if (G i j).1.natAbs = 6 then 0 else 2) else
  (if j < 6 then (if (G i j).1.natAbs = 6 then 0 else 2) else if (G i j).1 = 0 then 3 else 4)

/-- the products without the length factor -/
def val : ℕ → ℤ × ℤ | 0 => (6, 2) | 1 => (2, 2) | 2 => (-2, 2) | 3 => (0, 4) | 4 => (4, 0) | _ => (0, 0)
/-- which length factors -/
def pair (i j : Fin 16) : ℕ := (if i < 6 then 0 else 1) + (if j < 6 then 0 else 1)
def pairOf : ℕ → ℕ | 0 => 1 | 1 => 0 | 2 => 1 | _ => 2

theorem kinds : ∀ i j : Fin 16, i ≠ j → (G i j = val (kind i j) ∨ G i j = -val (kind i j)) ∧ pair i j = pairOf (kind i j) ∧ kind i j < 5 := by decide +kernel
theorem selfs : ∀ i : Fin 16, G i i = if i < 6 then (10, 2) else (12, 0) := by decide +kernel

/-- the absolute inner products of the kinds -/
noncomputable def W : ℕ → ℝ | 0 => c | 1 => a ^ 2 * ((1 + √5) / 2) | 2 => a * b * ((-1 + √5) / 2) | 3 => √5 / 3 | 4 => 1 / 3 | _ => 1

theorem ab_sq : (a * b) ^ 2 = (5 - √5) / 30 := by rw [mul_pow, a_sq, b_sq]; ring
theorem contact_eq : a * b * ((3 + √5) / 2) = c := by
  have p : 0 ≤ a * b * ((3 + √5) / 2) := mul_nonneg (mul_pos a_pos b_pos).le (by linarith [r5_lo])
  rw [← abs_of_nonneg p, ← abs_of_nonneg c_pos.le, ← sq_eq_sq_iff_abs_eq_abs, c_sq, mul_pow, ab_sq]
  linear_combination ((-1 - √5) / 120) * r5

theorem W_lt : ∀ k : ℕ, 0 < k → k < 5 → W k < c := by
  have lo := r5_lo; have hi := r5_hi
  have key : ∀ w : ℝ, 0 ≤ w → w ^ 2 < c ^ 2 → w < c := fun w _ q => lt_of_pow_lt_pow_left₀ 2 c_pos.le q
  intro k h0 h5
  interval_cases k
  · refine key _ (mul_nonneg (sq_nonneg _) (by linarith)) ?_
    show (a ^ 2 * ((1 + √5) / 2)) ^ 2 < _
    rw [c_sq, a_sq]; have : ((5 - √5) / 10 * ((1 + √5) / 2)) = √5 / 5 := by linear_combination (-1 / 20) * r5
    rw [this, div_pow, r5]; linarith
  · rw [← contact_eq]
    show a * b * ((-1 + √5) / 2) < _
    exact mul_lt_mul_of_pos_left (by linarith) (mul_pos a_pos b_pos)
  · refine key _ (show (0 : ℝ) ≤ √5 / 3 by positivity) ?_
    show (√5 / 3) ^ 2 < _
    rw [c_sq, div_pow, r5]; linarith
  · refine key _ (show (0 : ℝ) ≤ 1 / 3 by norm_num) ?_
    show (1 / 3 : ℝ) ^ 2 < _
    rw [c_sq]; linarith

theorem ss (i j : Fin 16) : s i * s j = if pair i j = 0 then a ^ 2 else if pair i j = 1 then a * b else b ^ 2 := by
  by_cases hi : i < 6 <;> by_cases hj : j < 6 <;> simp [s, pair, hi, hj, pow_two, mul_comm]

/-- the value of a kind with its length factors -/
theorem val_eq (i j : Fin 16) (ne : i ≠ j) : s i * s j * (((val (kind i j)).1 + (val (kind i j)).2 * √5) / 4) = W (kind i j) := by
  obtain ⟨_, p, k5⟩ := kinds i j ne
  rw [ss, p]
  have : ∀ k : ℕ, k < 5 → (if pairOf k = 0 then a ^ 2 else if pairOf k = 1 then a * b else b ^ 2) * (((val k).1 + (val k).2 * √5) / 4) = W k := by
    intro k hk
    interval_cases k <;> simp only [pairOf, val, W, b_sq, ← contact_eq] <;> norm_num <;> first | (left; ring) | ring
  exact this _ k5

theorem abs_inner (i j : Fin 16) (ne : i ≠ j) : |⟪X i, X j⟫| = W (kind i j) := by
  have v := val_eq i j ne
  have nn : ∀ k, 0 ≤ W k := fun k => by
    have := a_pos; have := b_pos; have := c_pos; have := r5_lo
    unfold W; split
    · exact c_pos.le
    · exact mul_nonneg (sq_nonneg _) (by linarith)
    · exact mul_nonneg (by positivity) (by linarith)
    all_goals positivity
  rw [inner_eq]
  rcases (kinds i j ne).1 with g | g <;> rw [g]
  · rw [v, abs_of_nonneg (nn _)]
  · rw [← abs_of_nonneg (nn (kind i j)), ← v, ← abs_neg]
    congr 1; push_cast [Prod.fst_neg, Prod.snd_neg]; ring

theorem unit : OnSphere X := fun i => by
  have e : ⟪X i, X i⟫ = (1 : ℝ) := by
    rw [inner_eq, selfs, ss]
    by_cases hi : i < 6
    · simp only [pair, hi, if_true, add_zero, a_sq]; push_cast; linear_combination (-1 / 20) * r5
    · simp only [pair, hi, if_false, b_sq]; norm_num
  rw [real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg (X i)]

theorem W_le {k : ℕ} (h : k < 5) : W k ≤ c := by
  rcases Nat.eq_zero_or_pos k with rfl | p
  · exact le_rfl
  · exact (W_lt k p h).le

theorem W_iff {k : ℕ} (h : k < 5) : W k = c ↔ k = 0 := ⟨fun e => by_contra fun q => (W_lt k (Nat.pos_of_ne_zero q) h).ne e, fun e => by rw [e]; rfl⟩

/-- **`X` is a packing of 16 lines with coherence `c`.** -/
theorem sepX : SepL c X := ⟨unit, fun i j ne => by rw [abs_inner i j ne]; exact W_le (kinds i j ne).2.2⟩

/-- **exactly 30 pairs have the angle `arccos c`** -/
theorem contacts : {p : Fin 16 × Fin 16 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 30 := by
  have e : {p : Fin 16 × Fin 16 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c} = ↑(Finset.univ.filter fun p : Fin 16 × Fin 16 => p.1 < p.2 ∧ kind p.1 p.2 = 0) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun l => ?_
    rw [abs_inner _ _ l.ne, W_iff (kinds _ _ l.ne).2.2]
  rw [e, Set.ncard_coe_finset]
  decide +kernel

/-! ## The inner products of the lift -/

theorem h32 : (32 : ℕ) = 16 + 16 := rfl

def sgn (k : Fin 32) : ℤ := if k.1 < 16 then 1 else -1

theorem lift_inner (k l : Fin 32) : ⟪lift h32 X k, lift h32 X l⟫ = sgn k * sgn l * ⟪X (lineOf h32 k), X (lineOf h32 l)⟫ := by
  have e : ∀ k : Fin 32, signOf 16 k = (sgn k : ℝ) := fun k => by unfold signOf sgn; split <;> simp
  rw [lift_eq, lift_eq, real_inner_smul_left, real_inner_smul_right, e, e]; ring

theorem lift_kind (k l : Fin 32) (ne : lineOf h32 k ≠ lineOf h32 l) (pos : sgn k * sgn l * (G (lineOf h32 k) (lineOf h32 l)).1 = (val (kind (lineOf h32 k) (lineOf h32 l))).1 ∧
    sgn k * sgn l * (G (lineOf h32 k) (lineOf h32 l)).2 = (val (kind (lineOf h32 k) (lineOf h32 l))).2) : ⟪lift h32 X k, lift h32 X l⟫ = W (kind (lineOf h32 k) (lineOf h32 l)) := by
  rw [lift_inner, inner_eq, ← val_eq _ _ ne, ← pos.1, ← pos.2]; push_cast; ring

/-- the 30 edges from a vertex to a face are contacts -/
theorem spoke_prod : ∀ e ∈ spokes, ⟪lift h32 X e.1, lift h32 X e.2⟫ = c := fun e he => by
  have := (by decide +kernel : ∀ e ∈ spokes, lineOf h32 e.1 ≠ lineOf h32 e.2 ∧ kind (lineOf h32 e.1) (lineOf h32 e.2) = 0 ∧
    sgn e.1 * sgn e.2 * (G (lineOf h32 e.1) (lineOf h32 e.2)).1 = (val (kind (lineOf h32 e.1) (lineOf h32 e.2))).1 ∧
    sgn e.1 * sgn e.2 * (G (lineOf h32 e.1) (lineOf h32 e.2)).2 = (val (kind (lineOf h32 e.1) (lineOf h32 e.2))).2) e he
  rw [lift_kind _ _ this.1 this.2.2, this.2.1]; rfl

/-- the 15 edges between two faces have the product `√5 / 3` -/
theorem base_prod : ∀ e ∈ bases, ⟪lift h32 X e.1, lift h32 X e.2⟫ = √5 / 3 := fun e he => by
  have := (by decide +kernel : ∀ e ∈ bases, lineOf h32 e.1 ≠ lineOf h32 e.2 ∧ kind (lineOf h32 e.1) (lineOf h32 e.2) = 3 ∧
    sgn e.1 * sgn e.2 * (G (lineOf h32 e.1) (lineOf h32 e.2)).1 = (val (kind (lineOf h32 e.1) (lineOf h32 e.2))).1 ∧
    sgn e.1 * sgn e.2 * (G (lineOf h32 e.1) (lineOf h32 e.2)).2 = (val (kind (lineOf h32 e.1) (lineOf h32 e.2))).2) e he
  rw [lift_kind _ _ this.1 this.2.2, this.2.1]; rfl

/-- the theorem follows from the uniqueness -/
theorem lines16_of_unique (u : ∀ Y : Fin 16 → V, SepL c Y → CongruentL Y X) : Lines16 := ⟨sepX, contacts, u⟩

end L16
#print axioms L16.lines16_of_unique
#print axioms L16.base_prod
