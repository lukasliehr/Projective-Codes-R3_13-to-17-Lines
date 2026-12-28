import Mathlib
import Lines.LeastAngle
import L16.Proof

/-!
# The optimal packing of 16 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 16`: the six axes through
opposite vertices and the ten axes through opposite faces of a regular icosahedron are the best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `arccos √((5 + 2 √5) / 15) = 37.3773681406…°` (`optimal_16_lines`).

The definitions and the statement are the same as in `Showcase16.lean`. The proof uses the theorem
`L16.lines16` of the library, which says the same in terms of inner products;
`Lines.LeastAngle` translates it into angles.
-/

noncomputable section

open Tammes.LeastDistance (degrees_between cosSum)

namespace Lines16

/-! ## Lines and their least angle -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Sixteen lines through the origin, given by sixteen unit vectors. The lines have the labels
`0, …, 15`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 16 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 16 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 16 → Point) (i j : Fin 16) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 16)` is the type of the permutations
of the labels `0, …, 15`. -/
def Congruent (Y Z : Fin 16 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 16)) (ε : Fin 16 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 16 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The sixteen axes of the icosahedron -/

/-- The golden ratio. -/
def φ : ℝ := (1 + √5) / 2

/-- The factor that gives the vector `(0, 1, φ)` the length 1. -/
def a : ℝ := 1 / √(1 + φ ^ 2)

/-- The factor that gives the vector `(1, 1, 1)` the length 1. -/
def b : ℝ := 1 / √3

/-- The six axes through opposite vertices (labels 0 to 5) and the ten axes through the centres of
opposite faces (labels 6 to 15) of a regular icosahedron. Here `!₂[x, y, z]` is the Euclidean
vector with coordinates `(x, y, z)`, `a • v` is the multiple of the vector `v` by the number `a`,
and `![x₀, …, x₁₅]` is the family with the entries `x₀, …, x₁₅`. -/
def X : Fin 16 → Point :=
  ![a • !₂[0, 1, φ],
    a • !₂[φ, 0, 1],
    a • !₂[1, φ, 0],
    a • !₂[0, 1, -φ],
    a • !₂[-φ, 0, 1],
    a • !₂[1, -φ, 0],
    b • !₂[1, 1, 1],
    b • !₂[1, 1, -1],
    b • !₂[1, -1, 1],
    b • !₂[1, -1, -1],
    b • !₂[0, φ, φ⁻¹],
    b • !₂[φ⁻¹, 0, φ],
    b • !₂[φ, φ⁻¹, 0],
    b • !₂[0, φ, -φ⁻¹],
    b • !₂[-φ⁻¹, 0, φ],
    b • !₂[φ, -φ⁻¹, 0]]

/-- The 30 pairs of labels of lines at the least angle, each with the smaller label first: every
axis through two vertices together with the five axes through the centres of the faces that meet at
one of these vertices. -/
def contacts : List (Fin 16 × Fin 16) :=
  [(0, 6), (0, 9), (0, 10), (0, 11), (0, 14), (1, 6), (1, 8), (1, 11), (1, 12), (1, 15),
   (2, 6), (2, 7), (2, 10), (2, 12), (2, 13), (3, 7), (3, 8), (3, 11), (3, 13), (3, 14),
   (4, 7), (4, 9), (4, 12), (4, 14), (4, 15), (5, 8), (5, 9), (5, 10), (5, 13), (5, 15)]

/-! ## The main theorem -/

/-- **The optimal packing of 16 lines in `ℝ³`.** The sixteen axes `X` of the regular icosahedron
have the following properties.

* No 16 lines have a greater least angle than `X`, and 16 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* The least angle of `X` is `arccos √((5 + 2 √5) / 15)`.
* This angle has `37.3773681406…` degrees.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 30 pairs. -/
theorem optimal_16_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos √((5 + 2 * √5) / 15) ∧
    37.3773681406 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 37.3773681407 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨sep, -, unique⟩ := L16.lines16
  -- the pairs with `|⟨X i, X j⟩| = c` are those of the list
  have mem : ∀ i j : Fin 16, i < j →
      (|inner ℝ (X i) (X j)| = L16.c ↔ (i, j) ∈ contacts) := fun i j h => by
    have k : L16.kind i j = 0 ↔ (i, j) ∈ contacts :=
      (by decide +kernel : ∀ i j : Fin 16, i < j → (L16.kind i j = 0 ↔ (i, j) ∈ contacts)) i j h
    rw [← k, ← L16.W_iff (L16.kinds i j h.ne).2.2, ← L16.abs_inner i j h.ne]
    exact Iff.rfl
  have h0 : 0 ≤ L16.c := L16.c_pos.le
  -- the least angle of `X` is `arccos c`
  have contact : |inner ℝ (X 0) (X 6)| = L16.c := (mem 0 6 (by decide)).mpr (by decide)
  have least : leastAngle X = Real.arccos L16.c :=
    Lines.LeastAngle.least_eq sep (a := 0) (b := 6) (by decide) contact
  have h1 : L16.c ≤ 1 := contact ▸ (Lines.LeastAngle.abs_mem (sep.1 0) (sep.1 6)).2
  -- decimals of the angle
  have r : (2.23606797749978969 : ℝ) ≤ √5 ∧ √5 ≤ 2.23606797749978970 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  have lo : (0.794654472291766 : ℝ) ≤ L16.c := Real.le_sqrt_of_sq_le (by norm_num; linarith [r.1])
  have hi : L16.c ≤ 0.794654472291767 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith [r.2]⟩
  have degrees := degrees_between (d₁ := 37.3773681406) (d₂ := 37.3773681407)
    (r₁ := 0.6523581397838) (r₂ := 0.6523581397848) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosSum]) (by norm_num [cosSum])
  refine ⟨⟨sep.1, fun Y hY => ?_⟩, least, ?_, ?_, fun i j h => ?_⟩
  · exact Lines.LeastAngle.greatest h0 h1 least unique (a := 0) (b := 6) (by decide) hY
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [IsContact, least, ← mem i j h]
    exact Lines.LeastAngle.angle_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Lines16

end

#print axioms Lines16.optimal_16_lines
