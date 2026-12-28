import Lines.RefPoly
import L13.Loc
import L13.RefD
import L13.Statement

/-! # 13 lines: the best configuration in closed form

The coherence is the root of `Q c = c ^ 5 + 13 c ^ 4 + 42 c ^ 3 + 42 c ^ 2 - 75 c + 9` in the interval `(.71, 1)`. The coordinates of the 13 points are polynomials in `c` of degree at most 4,
multiplied by the square roots of three numbers of the same kind (`conf`, data in `L13/RefD.lean`). -/

noncomputable section
namespace L13
open Tammes Lines Lines.RefPoly

def Q (c : ℝ) : ℝ := c ^ 5 + 13 * c ^ 4 + 42 * c ^ 3 + 42 * c ^ 2 - 75 * c + 9

/-- the 13 lines, as a function of the number `c` -/
def conf (c : ℝ) : Fin 13 → V := RefPoly.conf RefD.data 13 c

theorem Q_mono {a b : ℝ} (ha : 71 / 100 ≤ a) (ab : a < b) : Q a < Q b := by
  have e : Q b - Q a = (b - a) * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4 + 13 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) + 42 * (b ^ 2 + b * a + a ^ 2) + 42 * (b + a) - 75) := by
    unfold Q; ring
  have a0 : 0 ≤ a := by linarith
  have b0 : 71 / 100 ≤ b := by linarith
  have h2 : (71 / 100) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha 2
  have h3 : (71 / 100) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) b0 2
  have h4 : (71 / 100) * (71 / 100) ≤ b * a := mul_le_mul b0 ha (by norm_num) (by linarith)
  have : 0 < Q b - Q a := by
    rw [e]
    refine mul_pos (by linarith) ?_
    have : 0 ≤ b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4 + 13 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by positivity
    linarith
  linarith

/-- the polynomial has one root in `(.71, 1)`; the interval has the length `10⁻³⁰` -/
theorem root : ∃ c : ℝ, Q c = 0 ∧ 768137376314584822942453198303 / 10 ^ 30 ≤ c ∧ c ≤ 768137376314584822942453198304 / 10 ^ 30 := by
  have cont : ContinuousOn Q (Set.Icc (768137376314584822942453198303 / 10 ^ 30) (768137376314584822942453198304 / 10 ^ 30)) := by
    unfold Q; fun_prop
  obtain ⟨c, h, e⟩ := intermediate_value_Icc (by norm_num) cont (show (0:ℝ) ∈ _ from ⟨by unfold Q; norm_num, by unfold Q; norm_num⟩)
  exact ⟨c, e, h.1, h.2⟩
theorem root_unique {a b : ℝ} (ha : Q a = 0) (hb : Q b = 0) (a0 : 71 / 100 ≤ a) (b0 : 71 / 100 ≤ b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := Q_mono a0 h; linarith
  · exact h
  · have := Q_mono b0 h; linarith

theorem isX {c : ℝ} (h : Q c = 0) (h0 : 71 / 100 ≤ c) : IsX c (conf c) := by
  obtain ⟨d, e, h1, h2⟩ := root
  obtain rfl : c = d := root_unique h e h0 (by linarith [show (71 / 100 : ℝ) ≤ 768137376314584822942453198303 / 10 ^ 30 by norm_num])
  refine refL (n := 13) (N := 26) rfl RefD.data (by decide +kernel) ?_ (le_trans (le_of_eq (by simp only [RefD.data]; push_cast; ring)) h1) (h2.trans (le_of_eq (by simp only [RefD.data]; push_cast; norm_num))) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold IsRoot
  simp only [RefD.data, pev, List.length_cons, List.length_nil]
  unfold Q at h
  push_cast; linarith

theorem exists_X : ∃ (c : ℝ) (X : Fin 13 → V), Q c = 0 ∧ 71 / 100 ≤ c ∧ X = conf c ∧ IsX c X := by
  obtain ⟨c, e, h1, h2⟩ := root
  have : 71 / 100 ≤ c := by linarith [show (71 / 100 : ℝ) ≤ 768137376314584822942453198303 / 10 ^ 30 by norm_num]
  exact ⟨c, _, e, this, rfl, isX e this⟩

/-- the configuration of the statement -/
theorem best_eq (c : ℝ) : best c = conf c := by
  funext i
  refine PiLp.ext fun m => ?_
  fin_cases i <;> fin_cases m <;>
    simp [best, x, y, z, u, v, conf, RefPoly.conf, RefPoly.crd, Tammes.RefK.mk3, RefD.data, RefPoly.Data.pw, RefPoly.Data.px, pev] <;> ring_nf

theorem Root.isX {c : ℝ} (r : Root c) : IsX c (best c) := by
  rw [best_eq]; exact L13.isX (by unfold Q; exact r.eq) r.lo.le

theorem exists_root : ∃ c, Root c := by
  obtain ⟨c, e, h1, h2⟩ := root
  refine ⟨c, ?_, ?_, e⟩
  · linarith [show (71 / 100 : ℝ) < 768137376314584822942453198303 / 10 ^ 30 by norm_num]
  · linarith [show (768137376314584822942453198304 / 10 ^ 30 : ℝ) < 1 by norm_num]

/-- the theorem follows from the uniqueness -/
theorem lines13_of_unique (u : ∀ (c : ℝ) (X : Fin 13 → V), IsX c X → ∀ Y : Fin 13 → V, SepL c Y → CongruentL Y X) : Lines13 := by
  obtain ⟨c, r⟩ := exists_root
  exact ⟨c, r, r.isX.sepc, r.isX.card, u c _ r.isX⟩

end L13
#print axioms L13.exists_X
#print axioms L13.Root.isX
#print axioms L13.lines13_of_unique
