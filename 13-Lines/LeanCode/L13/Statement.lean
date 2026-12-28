import Lines.Model

/-! # The theorem for 13 lines

The best configuration has coordinates that are polynomials in its coherence `c`, multiplied by two square roots `u c`, `v c`; `c` is a root of a polynomial of degree 5. The rotation by `180°` about
the third axis is a symmetry of the 13 lines. -/

namespace L13
open Tammes Lines
open scoped RealInnerProductSpace

noncomputable def u (c : ℝ) : ℝ := √((568 - 281 * c - 293 * c ^ 2 - 91 * c ^ 3 - 7 * c ^ 4) / 32)
noncomputable def v (c : ℝ) : ℝ := √((59 + 138 * c + 60 * c ^ 2 + 14 * c ^ 3 + c ^ 4) / 64)
noncomputable def x (c : ℝ) : Fin 13 → ℝ := ![
  162 * c - 126 * c ^ 2 - 90 * c ^ 3 - 18 * c ^ 4, -99 + 252 * c - 90 * c ^ 2 - 36 * c ^ 3 - 3 * c ^ 4, 54 - 54 * c + 18 * c ^ 2 + 6 * c ^ 3,
  36 + 72 * c - 72 * c ^ 2 - 48 * c ^ 3 - 12 * c ^ 4, -36 - 72 * c + 72 * c ^ 2 + 48 * c ^ 3 + 12 * c ^ 4, -72 * c, 72 * c, 162 * c - 126 * c ^ 2 - 90 * c ^ 3 - 18 * c ^ 4,
  54 - 54 * c + 18 * c ^ 2 + 6 * c ^ 3, 54 - 102 * c - 18 * c ^ 2 + 6 * c ^ 3 + 4 * c ^ 4, 72 * c, -72 * c, 72]
noncomputable def y (c : ℝ) : Fin 13 → ℝ := ![
  -288 + 2520 * c - 1584 * c ^ 2 - 1224 * c ^ 3 - 288 * c ^ 4, -108 + 1044 * c - 900 * c ^ 2 - 468 * c ^ 3 - 48 * c ^ 4, 45 - 216 * c + 126 * c ^ 2 + 48 * c ^ 3 - 3 * c ^ 4,
  -243 + 1818 * c - 1152 * c ^ 2 - 834 * c ^ 3 - 213 * c ^ 4, 243 - 1818 * c + 1152 * c ^ 2 + 834 * c ^ 3 + 213 * c ^ 4, 9 - 144 * c + 54 * c ^ 2 + 72 * c ^ 3 + 9 * c ^ 4,
  9 + 162 * c - 216 * c ^ 2 - 90 * c ^ 3 - 9 * c ^ 4, -288 + 2520 * c - 1584 * c ^ 2 - 1224 * c ^ 3 - 288 * c ^ 4, 45 - 216 * c + 126 * c ^ 2 + 48 * c ^ 3 - 3 * c ^ 4,
  72 - 852 * c + 540 * c ^ 2 + 372 * c ^ 3 + 92 * c ^ 4, -9 + 144 * c - 54 * c ^ 2 - 72 * c ^ 3 - 9 * c ^ 4, -9 - 162 * c + 216 * c ^ 2 + 90 * c ^ 3 + 9 * c ^ 4, 0]
noncomputable def z (c : ℝ) : Fin 13 → ℝ := ![
  42 - 18 * c - 18 * c ^ 2 - 6 * c ^ 3, 0, -21 - 18 * c + 12 * c ^ 2 + 10 * c ^ 3 + c ^ 4, 9 + 12 * c + 6 * c ^ 2 + 4 * c ^ 3 + c ^ 4, 9 + 12 * c + 6 * c ^ 2 + 4 * c ^ 3 + c ^ 4,
  -48 + 48 * c, -33 + 30 * c + 24 * c ^ 2 + 10 * c ^ 3 + c ^ 4, -42 + 18 * c + 18 * c ^ 2 + 6 * c ^ 3, 21 + 18 * c - 12 * c ^ 2 - 10 * c ^ 3 - c ^ 4, 0, -48 + 48 * c,
  -33 + 30 * c + 24 * c ^ 2 + 10 * c ^ 3 + c ^ 4, 0]

/-- the 13 lines, as a function of the number `c` -/
noncomputable def best (c : ℝ) (i : Fin 13) : V := !₂[x c i / 72, u c * y c i / 144, v c * z c i / 48]

/-- the equation for the coherence of the best configuration; there is one root between `71 / 100` and `1` -/
structure Root (c : ℝ) : Prop where
  lo : 71 / 100 < c
  hi : c < 1
  eq : c ^ 5 + 13 * c ^ 4 + 42 * c ^ 3 + 42 * c ^ 2 - 75 * c + 9 = 0

/-- The configuration `best c` has coherence `c`, attained by exactly 25 pairs, and every set of 13 lines with coherence at most `c` is congruent to it. -/
def Lines13 : Prop := ∃ c, Root c ∧ SepL c (best c) ∧ {p : Fin 13 × Fin 13 | p.1 < p.2 ∧ |⟪best c p.1, best c p.2⟫| = c}.ncard = 25 ∧
  ∀ Y : Fin 13 → V, SepL c Y → CongruentL Y (best c)

end L13
