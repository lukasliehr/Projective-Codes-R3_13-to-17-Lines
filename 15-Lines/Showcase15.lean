import Mathlib

/-!
# The optimal packing of 15 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 15`: there is a best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `38.1349423120…°` (`optimal_15_lines`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase15_WithProofs.lean`.
-/

noncomputable section

open Real (arccos cos sin)
open scoped Real

namespace Lines15

/-! ## Lines and their least angle -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Fifteen lines through the origin, given by fifteen unit vectors. The lines have the labels
`0, …, 14`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 15 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def lineAngle (x y : Point) : ℝ :=
  arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 15 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 15 → Point) (i j : Fin 15) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 15)` is the type of the permutations
of the labels `0, …, 14`. -/
def Congruent (Y Z : Fin 15 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 15)) (ε : Fin 15 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 15 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / π

/-! ## The best configuration -/

/-- The point of the unit sphere with the given latitude and longitude, in radians. -/
def point (latitude longitude : ℝ) : Point :=
  !₂[cos latitude * cos longitude, cos latitude * sin longitude, sin latitude]

/-- The latitude of the first pentagon. Two neighbouring vertices of this pentagon have the inner
product `c`. -/
def α (c : ℝ) : ℝ := arccos √((1 - c) / (1 - cos (2 * π / 5)))

/-- The latitude of the second pentagon. This latitude and that of the third pentagon are such that
a vertex of the second and a vertex of the third pentagon have the inner product `c` if their
longitudes differ by `π / 5`, and `-c` if they differ by `π`. -/
def β (c : ℝ) : ℝ := (arccos c + arccos ((3 - cos (π / 5)) / (1 + cos (π / 5)) * c)) / 2

/-- The latitude of the third pentagon. -/
def γ (c : ℝ) : ℝ := (arccos c - arccos ((3 - cos (π / 5)) / (1 + cos (π / 5)) * c)) / 2

/-- The equation for the cosine `c` of the least angle, with an interval of the length `10⁻¹⁸` that
contains `c`. The equation says that a vertex of the first pentagon and a vertex of the second one
whose longitudes differ by `π / 5` have the inner product `c`. -/
def IsRoot (c : ℝ) : Prop :=
  0.786558571135581307 < c ∧ c < 0.786558571135581308 ∧
    cos (π / 5) * cos (α c) * cos (β c) + sin (α c) * sin (β c) = c

/-- The best configuration, as a function of the number `c`. The unit vectors on the lines are the
vertices of three regular pentagons on circles of latitude, with the labels `0, …, 4`, `5, …, 9` and
`10, …, 14`. The second pentagon is turned by the angle `π / 5` against the two others.
In the formulas the label `i` is used as a number. -/
def X (c : ℝ) (i : Fin 15) : Point :=
  if i < 5 then point (α c) (2 * π * i / 5)
  else if i < 10 then point (β c) (π * (2 * i + 1) / 5)
  else point (γ c) (2 * π * i / 5)

/-- The 30 pairs of labels of lines at the least angle, each with the smaller label first. -/
def contacts : List (Fin 15 × Fin 15) :=
  [(0, 1), (0, 4), (0, 5), (0, 9), (1, 2), (1, 5), (1, 6), (2, 3), (2, 6), (2, 7), (3, 4),
   (3, 7), (3, 8), (4, 8), (4, 9), (5, 10), (5, 11), (5, 13), (6, 11), (6, 12), (6, 14),
   (7, 10), (7, 12), (7, 13), (8, 11), (8, 13), (8, 14), (9, 10), (9, 12), (9, 14)]

/-! ## The main theorem -/

/-- **The optimal packing of 15 lines in `ℝ³`.** There is a solution `c` of the equation `IsRoot c`
such that the configuration `X c` has the following properties.

* No 15 lines have a greater least angle than `X c`, and 15 lines `Y` have the same least angle
  exactly when they arise from `X c` by an orthogonal transformation and a relabelling of the lines.
* The least angle is `arccos c`, or `38.1349423120…` degrees.
* Two lines of `X c` have the least angle exactly when their pair of labels is in the list
  `contacts` of 30 pairs. -/
theorem optimal_15_lines :
    ∃ c : ℝ, IsRoot c ∧
      IsUniqueMaximizer (X c) ∧
      leastAngle (X c) = arccos c ∧
      38.1349423120 < inDegrees (leastAngle (X c)) ∧ inDegrees (leastAngle (X c)) < 38.1349423121 ∧
      ∀ i j, i < j → (IsContact (X c) i j ↔ (i, j) ∈ contacts) := by
  sorry

end Lines15
