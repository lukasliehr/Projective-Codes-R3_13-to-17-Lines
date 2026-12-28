import Mathlib
import Lines.LeastAngle
import L14.Proof

/-!
# The optimal packing of 14 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 14`: there is a best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `38.6824218627…°` (`optimal_14_lines`).

The definitions and the statement are the same as in `Showcase14.lean`. The proof uses the theorem
`L14.lines14` of the library, which says the same in terms of inner products;
`Lines.LeastAngle` translates it into angles.
-/

noncomputable section

open Lines.LeastAngle (angle_eq_iff greatest least_eq mem_list_of_card)
open Tammes.LeastDistance (cosSum degrees_between tableInner)

namespace Lines14

/-! ## Lines and their least angle -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Fourteen lines through the origin, given by fourteen unit vectors. The lines have the labels
`0, …, 13`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 14 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 14 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 14 → Point) (i j : Fin 14) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 14)` is the type of the permutations
of the labels `0, …, 13`. -/
def Congruent (Y Z : Fin 14 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 14)) (ε : Fin 14 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 14 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The best configuration in decimals -/

/-- Fourteen vectors with explicit decimal coordinates, which approximate the best configuration.
The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …]` is the family with the entries
`x₀`, …. -/
def X₀ : Fin 14 → Point :=
  ![!₂[-0.617988284571, -0.464883723535, -0.634013882912],
    !₂[-0.186440862588, -0.463233748707, 0.866403081029],
    !₂[0.744072179751, -0.660003835088, 0.103689579949],
    !₂[-0.921651762741, -0.384675150218, -0.050823784212],
    !₂[0.275629047122, 0.001791757004, 0.961262408497],
    !₂[-0.546286091292, 0.091852547296, 0.832547065346],
    !₂[-0.053760026640, 0.952182614438, -0.300762577955],
    !₂[0.936601319641, -0.174582147686, -0.303807573565],
    !₂[-0.872943410550, 0.124518776584, -0.471661824038],
    !₂[0.362232053321, 0.907480086271, 0.212762385230],
    !₂[-0.440712543166, 0.578007798857, -0.686789224403],
    !₂[0.292158717521, -0.902911505057, -0.315268294969],
    !₂[-0.565454441492, -0.726183331316, 0.391048646483],
    !₂[0.069674505756, -0.551846796126, -0.831029829100]]

/-- The 26 pairs of labels of lines at the least angle, each with the smaller label first. -/
def contacts : List (Fin 14 × Fin 14) :=
  [(0, 3), (0, 4), (0, 8), (0, 9), (1, 4), (1, 5), (1, 10), (1, 12), (2, 7), (2, 8), (2, 10),
   (2, 11), (3, 7), (3, 8), (3, 12), (4, 10), (4, 13), (5, 7), (5, 13), (6, 9), (6, 10),
   (6, 11), (8, 10), (9, 11), (9, 12), (11, 13)]

/-! ## Preparations for the proof -/

/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 14) (k : Fin 3) : X₀ i k = (L14.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, L14.table]

/-- For all pairs that are not in the list `contacts`, the absolute value of the inner product in the
table is clearly smaller than the cosine of the least angle (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 14, i < j → (i, j) ∉ contacts →
    |tableInner L14.table i j| + 10 ^ 14 < 780622192785236 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The optimal packing of 14 lines in `ℝ³`.** There is a configuration `X` with the following
properties.

* No 14 lines have a greater least angle than `X`, and 14 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 13` of the lines and `k` through the coordinates `0, 1, 2`.
* The least angle is `38.6824218627…` degrees, and its cosine lies between `0.780622192785236` and
  `0.780622192785237`.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 26 pairs. -/
theorem optimal_14_lines :
    ∃ X : Fin 14 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      38.6824218627 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 38.6824218628 ∧
      0.780622192785236 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.780622192785237 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := L14.lines14
  -- the pairs with `|⟨X i, X j⟩| = c` are those of the list
  have mem : ∀ i j, i < j → (|inner ℝ (X i) (X j)| = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 780622192785236) (by push_cast; exact lo) card far h
  -- the least angle of `X` is `arccos c`
  have least : leastAngle X = Real.arccos c :=
    least_eq sep (a := 0) (b := 3) (by decide) ((mem 0 3 (by decide)).mpr (by decide))
  have h0 : 0 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastAngle X) = c := by rw [least, Real.cos_arccos (by linarith) h1]
  have degrees := degrees_between (d₁ := 38.6824218627) (d₂ := 38.6824218628)
    (r₁ := 0.6751356241497161) (r₂ := 0.6751356241505895) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosSum]) (by norm_num [cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique (a := 0) (b := 3) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; linarith
  · rw [cosine]; linarith
  · rw [IsContact, least, ← mem i j h]
    exact angle_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Lines14

end

#print axioms Lines14.optimal_14_lines
