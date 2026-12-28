import Lines.Model

/-! # The theorem for 15 lines

The best configuration: three regular pentagons on the sphere at the latitudes `α c`, `β c`, `γ c`, the second one turned by `36°`. `c` is the root of
`p cos α cos β + sin α sin β = c` with `p = cos (π / 5)` (`Root c`); its existence is proved in `L15/Exact.lean`. Labels: 0 to 4, 5 to 9 and 10 to 14 for the three pentagons. -/

namespace L15
open Tammes Lines Real
open scoped RealInnerProductSpace

/-- `cos (π / 5)` -/
noncomputable def p : ℝ := (1 + √5) / 4
/-- `cos (2 π / 5)` -/
noncomputable def q : ℝ := (√5 - 1) / 4
noncomputable def μ : ℝ := (3 - p) / (1 + p)
/-- the latitudes of the pentagons -/
noncomputable def α (c : ℝ) : ℝ := arccos √((1 - c) / (1 - q))
noncomputable def β (c : ℝ) : ℝ := (arccos c + arccos (μ * c)) / 2
noncomputable def γ (c : ℝ) : ℝ := (arccos c - arccos (μ * c)) / 2

noncomputable def point (latitude longitude : ℝ) : V := !₂[cos latitude * cos longitude, cos latitude * sin longitude, sin latitude]

/-- the 15 lines, as a function of the number `c` -/
noncomputable def conf (c : ℝ) (i : Fin 15) : V :=
  if i < 5 then point (α c) (2 * π * i / 5) else if i < 10 then point (β c) (π * (2 * i + 1) / 5) else point (γ c) (2 * π * i / 5)

/-- the equation for the coherence of the best configuration, with an interval that contains only one root -/
structure Root (c : ℝ) : Prop where
  lo : 786558571135581307 / 10 ^ 18 < c
  hi : c < 786558571135581308 / 10 ^ 18
  eq : p * cos (α c) * cos (β c) + sin (α c) * sin (β c) = c

/-- The configuration `conf c` has coherence `c`, attained by exactly 30 pairs, and every set of 15 lines with coherence at most `c` is congruent to it. -/
def Lines15 : Prop := ∃ c, Root c ∧ SepL c (conf c) ∧ {p : Fin 15 × Fin 15 | p.1 < p.2 ∧ |⟪conf c p.1, conf c p.2⟫| = c}.ncard = 30 ∧
  ∀ Y : Fin 15 → V, SepL c Y → CongruentL Y (conf c)

end L15
