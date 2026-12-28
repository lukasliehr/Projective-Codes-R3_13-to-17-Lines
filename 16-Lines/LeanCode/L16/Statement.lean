import Lines.Model

/-! # The theorem for 16 lines

The best configuration `X`: the 6 axes through opposite vertices (labels 0 to 5) and the 10 axes through opposite faces (6 to 15) of a regular icosahedron. The coherence is
`c = √((5 + 2 √5) / 15)`. -/

namespace L16
open Tammes Lines
open scoped RealInnerProductSpace

/-- the largest `|⟪X i, X j⟫|` -/
noncomputable def c : ℝ := √((5 + 2 * √5) / 15)
/-- the golden ratio -/
noncomputable def φ : ℝ := (1 + √5) / 2
noncomputable def a : ℝ := 1 / √(1 + φ ^ 2)
noncomputable def b : ℝ := 1 / √3

/-- the 16 lines -/
noncomputable def X : Fin 16 → V := ![
  a • !₂[0, 1, φ], a • !₂[φ, 0, 1], a • !₂[1, φ, 0], a • !₂[0, 1, -φ], a • !₂[-φ, 0, 1], a • !₂[1, -φ, 0],
  b • !₂[1, 1, 1], b • !₂[1, 1, -1], b • !₂[1, -1, 1], b • !₂[1, -1, -1],
  b • !₂[0, φ, φ⁻¹], b • !₂[φ⁻¹, 0, φ], b • !₂[φ, φ⁻¹, 0], b • !₂[0, φ, -φ⁻¹], b • !₂[-φ⁻¹, 0, φ], b • !₂[φ, -φ⁻¹, 0]]

/-- `X` has coherence `c`, attained by exactly 30 pairs, and every set of 16 lines with coherence at most `c` is congruent to `X`. In particular no 16 lines have a smaller coherence. -/
def Lines16 : Prop := SepL c X ∧ {p : Fin 16 × Fin 16 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 30 ∧ ∀ Y : Fin 16 → V, SepL c Y → CongruentL Y X

/-- 30 of the 60 faces of the hull of `X, -X`, counterclockwise, one of each antipodal pair; label `k + 16` is the antipode of `k` -/
def half : List (Triple 32) := [(0, 6, 10), (0, 10, 25), (0, 11, 6), (0, 14, 11), (0, 25, 14), (1, 6, 11), (1, 8, 15), (1, 11, 8), (1, 12, 6), (1, 15, 12), (2, 6, 12), (2, 7, 13), (2, 10, 6),
  (2, 12, 7), (2, 13, 10), (3, 7, 30), (3, 13, 7), (3, 24, 13), (3, 27, 24), (3, 30, 27), (4, 14, 25), (4, 23, 14), (4, 25, 31), (4, 28, 23), (4, 31, 28), (5, 8, 29),
  (5, 9, 15), (5, 15, 8), (5, 26, 9), (5, 29, 26)]

/-- the edges from a vertex to a face centre, one of each antipodal pair: the 30 contacts -/
def spokes : List (Fin 32 × Fin 32) := [(0, 6), (0, 10), (0, 11), (0, 14), (0, 25), (1, 6), (1, 8), (1, 11), (1, 12), (1, 15), (2, 6), (2, 7), (2, 10), (2, 12), (2, 13), (3, 7), (3, 13), (3, 24), (3, 27),
  (3, 30), (4, 14), (4, 23), (4, 25), (4, 28), (4, 31), (5, 8), (5, 9), (5, 15), (5, 26), (5, 29)]

/-- the edges between two face centres, one of each antipodal pair: inner product `√5 / 3` -/
def bases : List (Fin 32 × Fin 32) := [(6, 10), (6, 11), (6, 12), (7, 12), (7, 13), (7, 30), (8, 11), (8, 15), (8, 29), (9, 15), (9, 26), (9, 30), (10, 13), (11, 14), (12, 15)]

end L16
