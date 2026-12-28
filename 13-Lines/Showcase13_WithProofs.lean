import Mathlib
import Lines.LeastAngle
import L13.Proof

/-!
# The optimal packing of 13 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 13`: there is a best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `39.8130797507…°` (`optimal_13_lines`).

The definitions and the statement are the same as in `Showcase13.lean`. The proof uses the theorem
`L13.lines13` of the library, which says the same in terms of inner products;
`Lines.LeastAngle` translates it into angles.
-/

noncomputable section

open Lines.LeastAngle (angle_eq_iff greatest least_eq)
open Tammes.LeastDistance (cosSum degrees_between)

namespace Lines13

/-! ## Lines and their least angle -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Thirteen lines through the origin, given by thirteen unit vectors. The lines have the labels
`0, …, 12`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 13 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 13 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 13 → Point) (i j : Fin 13) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 13)` is the type of the permutations
of the labels `0, …, 12`. -/
def Congruent (Y Z : Fin 13 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 13)) (ε : Fin 13 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 13 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The best configuration -/

/-- The equation for the cosine `c` of the least angle. It has one solution between `0.71` and
`1`. -/
def IsRoot (c : ℝ) : Prop :=
  0.71 < c ∧ c < 1 ∧ c ^ 5 + 13 * c ^ 4 + 42 * c ^ 3 + 42 * c ^ 2 - 75 * c + 9 = 0

/-- The common factor of the second coordinates. -/
def u (c : ℝ) : ℝ := √((568 - 281 * c - 293 * c ^ 2 - 91 * c ^ 3 - 7 * c ^ 4) / 32)

/-- The common factor of the third coordinates. -/
def v (c : ℝ) : ℝ := √((59 + 138 * c + 60 * c ^ 2 + 14 * c ^ 3 + c ^ 4) / 64)

/-- The first coordinates of the 13 vectors, multiplied by `72`. Here `![x₀, …]` is the family with
the entries `x₀`, …. -/
def x (c : ℝ) : Fin 13 → ℝ :=
  ![162 * c - 126 * c ^ 2 - 90 * c ^ 3 - 18 * c ^ 4,
    -99 + 252 * c - 90 * c ^ 2 - 36 * c ^ 3 - 3 * c ^ 4,
    54 - 54 * c + 18 * c ^ 2 + 6 * c ^ 3,
    36 + 72 * c - 72 * c ^ 2 - 48 * c ^ 3 - 12 * c ^ 4,
    -36 - 72 * c + 72 * c ^ 2 + 48 * c ^ 3 + 12 * c ^ 4,
    -72 * c,
    72 * c,
    162 * c - 126 * c ^ 2 - 90 * c ^ 3 - 18 * c ^ 4,
    54 - 54 * c + 18 * c ^ 2 + 6 * c ^ 3,
    54 - 102 * c - 18 * c ^ 2 + 6 * c ^ 3 + 4 * c ^ 4,
    72 * c,
    -72 * c,
    72]

/-- The second coordinates of the 13 vectors, multiplied by `144` and divided by `u c`. -/
def y (c : ℝ) : Fin 13 → ℝ :=
  ![-288 + 2520 * c - 1584 * c ^ 2 - 1224 * c ^ 3 - 288 * c ^ 4,
    -108 + 1044 * c - 900 * c ^ 2 - 468 * c ^ 3 - 48 * c ^ 4,
    45 - 216 * c + 126 * c ^ 2 + 48 * c ^ 3 - 3 * c ^ 4,
    -243 + 1818 * c - 1152 * c ^ 2 - 834 * c ^ 3 - 213 * c ^ 4,
    243 - 1818 * c + 1152 * c ^ 2 + 834 * c ^ 3 + 213 * c ^ 4,
    9 - 144 * c + 54 * c ^ 2 + 72 * c ^ 3 + 9 * c ^ 4,
    9 + 162 * c - 216 * c ^ 2 - 90 * c ^ 3 - 9 * c ^ 4,
    -288 + 2520 * c - 1584 * c ^ 2 - 1224 * c ^ 3 - 288 * c ^ 4,
    45 - 216 * c + 126 * c ^ 2 + 48 * c ^ 3 - 3 * c ^ 4,
    72 - 852 * c + 540 * c ^ 2 + 372 * c ^ 3 + 92 * c ^ 4,
    -9 + 144 * c - 54 * c ^ 2 - 72 * c ^ 3 - 9 * c ^ 4,
    -9 - 162 * c + 216 * c ^ 2 + 90 * c ^ 3 + 9 * c ^ 4,
    0]

/-- The third coordinates of the 13 vectors, multiplied by `48` and divided by `v c`. -/
def z (c : ℝ) : Fin 13 → ℝ :=
  ![42 - 18 * c - 18 * c ^ 2 - 6 * c ^ 3,
    0,
    -21 - 18 * c + 12 * c ^ 2 + 10 * c ^ 3 + c ^ 4,
    9 + 12 * c + 6 * c ^ 2 + 4 * c ^ 3 + c ^ 4,
    9 + 12 * c + 6 * c ^ 2 + 4 * c ^ 3 + c ^ 4,
    -48 + 48 * c,
    -33 + 30 * c + 24 * c ^ 2 + 10 * c ^ 3 + c ^ 4,
    -42 + 18 * c + 18 * c ^ 2 + 6 * c ^ 3,
    21 + 18 * c - 12 * c ^ 2 - 10 * c ^ 3 - c ^ 4,
    0,
    -48 + 48 * c,
    -33 + 30 * c + 24 * c ^ 2 + 10 * c ^ 3 + c ^ 4,
    0]

/-- The best configuration, as a function of the number `c`: thirteen unit vectors. Here
`!₂[a, b, d]` is the Euclidean vector with the coordinates `(a, b, d)`. -/
def X (c : ℝ) (i : Fin 13) : Point :=
  !₂[x c i / 72, u c * y c i / 144, v c * z c i / 48]

/-- The 25 pairs of labels of lines at the least angle, each with the smaller label first. -/
def contacts : List (Fin 13 × Fin 13) :=
  [(0, 1), (0, 2), (0, 3), (0, 9), (1, 6), (1, 7), (1, 11), (2, 3), (2, 4), (2, 11), (3, 5),
   (3, 8), (4, 7), (4, 8), (4, 10), (5, 9), (5, 12), (6, 8), (6, 11), (6, 12), (7, 8), (7, 9),
   (9, 10), (10, 12), (11, 12)]

/-! ## Preparations for the proof -/

/-- The library has the same configuration. -/
theorem X_eq (c : ℝ) : X c = L13.best c := rfl

/-- The pairs of the library, which are given by the points and their antipodes, are those of the
list `contacts`. -/
theorem listed : ∀ i j : Fin 13, i < j →
    (Lines.conL 13 L13.cont i j = true ↔ (i, j) ∈ contacts) := by
  decide +kernel

/-! ## The main theorem -/

/-- **The optimal packing of 13 lines in `ℝ³`.** There is a solution `c` of the equation `IsRoot c`
such that the configuration `X c` has the following properties.

* No 13 lines have a greater least angle than `X c`, and 13 lines `Y` have the same least angle
  exactly when they arise from `X c` by an orthogonal transformation and a relabelling of the lines.
* The least angle is `arccos c`, with `0.768137376314584 < c < 0.768137376314585`. This is
  `39.8130797507…` degrees.
* Two lines of `X c` have the least angle exactly when their pair of labels is in the list
  `contacts` of 25 pairs. -/
theorem optimal_13_lines :
    ∃ c : ℝ, IsRoot c ∧
      IsUniqueMaximizer (X c) ∧
      leastAngle (X c) = Real.arccos c ∧
      0.768137376314584 < c ∧ c < 0.768137376314585 ∧
      39.8130797507 < inDegrees (leastAngle (X c)) ∧ inDegrees (leastAngle (X c)) < 39.8130797508 ∧
      ∀ i j, i < j → (IsContact (X c) i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, root, sep, -, unique⟩ := L13.lines13
  rw [← X_eq] at sep unique
  have isRoot : IsRoot c := ⟨lt_of_le_of_lt (by norm_num) root.lo, root.hi, root.eq⟩
  have lo : 0.768137376314584 < c := by
    obtain ⟨d, e, h1, _⟩ := L13.root
    have h2 : (0.768137376314584 : ℝ) < d := lt_of_lt_of_le (by norm_num) h1
    rwa [L13.root_unique root.eq e root.lo.le (by linarith)]
  have hi : c < 0.768137376314585 := by
    obtain ⟨d, e, h1, h2⟩ := L13.root
    have h3 : (71 / 100 : ℝ) ≤ d := le_trans (by norm_num) h1
    rw [L13.root_unique root.eq e root.lo.le h3]
    exact lt_of_le_of_lt h2 (by norm_num)
  -- the pairs with `|⟨X c i, X c j⟩| = c` are those of the list
  have mem : ∀ i j, i < j → (|inner ℝ (X c i) (X c j)| = c ↔ (i, j) ∈ contacts) := fun i j h => by
    rw [X_eq, ← listed i j h]
    rcases (L13.Root.isX root).pair L13.sep_ok i j h with q | q
    · simp [q.1, q.2]
    · simp [q.1, q.2.ne]
  -- the least angle of `X c` is `arccos c`
  have least : leastAngle (X c) = Real.arccos c :=
    least_eq sep (a := 0) (b := 1) (by decide) ((mem 0 1 (by decide)).mpr (by decide))
  have h0 : 0 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have degrees := degrees_between (d₁ := 39.8130797507) (d₂ := 39.8130797508)
    (r₁ := 0.694869327009366) (r₂ := 0.6948693270102395) lo.le hi.le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosSum]) (by norm_num [cosSum])
  refine ⟨c, isRoot, ⟨sep.1, fun Y hY => ?_⟩, least, lo, hi, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique (a := 0) (b := 1) (by decide) hY
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [IsContact, least, ← mem i j h]
    exact angle_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Lines13

end

#print axioms Lines13.optimal_13_lines
