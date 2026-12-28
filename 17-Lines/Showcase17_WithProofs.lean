import Mathlib
import Lines.LeastAngle
import L17.Proof

/-!
# The optimal packing of 17 lines in three-dimensional space

How should `n` lines through the origin of `ℝ³` be placed so that the least angle between two of
them is as large as possible? This file states the solution for `n = 17`: there is a best
configuration, it is unique up to orthogonal transformations and relabelling of the lines, and its
least angle is `35.2352971930…°` (`optimal_17_lines`).

The definitions and the statement are the same as in `Showcase17.lean`. The proof uses the theorem
`L17.lines17` of the library, which says the same in terms of inner products;
`Lines.LeastAngle` translates it into angles.
-/

noncomputable section

open Lines.LeastAngle (angle_eq_iff greatest least_eq mem_list_of_card)
open Tammes.LeastDistance (cosSum degrees_between tableInner)

namespace Lines17

/-! ## Lines and their least angle -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Seventeen lines through the origin, given by seventeen unit vectors. The lines have the labels
`0, …, 16`, and `Y i` is a unit vector on the line with the label `i`. The vector `-Y i` gives the
same line. -/
def IsConfiguration (Y : Fin 17 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The angle between the lines through the unit vectors `x` and `y`, in radians. It lies between
`0` and `π / 2`. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

/-- The least angle of a configuration: the smallest of the angles between two lines with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastAngle (Y : Fin 17 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

/-- The angle between the lines `i` and `j` is the least angle of the configuration. -/
def IsContact (Y : Fin 17 → Point) (i j : Fin 17) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

/-- The lines of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. The unit vector on each line can be chosen in two ways, and `ε i` compares the
choices. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 17)` is the type of the permutations
of the labels `0, …, 16`. -/
def Congruent (Y Z : Fin 17 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 17)) (ε : Fin 17 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least angle, and the configurations with the
same least angle are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 17 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The best configuration in decimals -/

/-- Seventeen vectors with explicit decimal coordinates, which approximate the best configuration.
The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …]` is the family with the entries
`x₀`, …. -/
def X₀ : Fin 17 → Point :=
  ![!₂[-0.090944577570, -0.675627546389, 0.731612262316],
    !₂[0.244310134579, -0.613879629970, -0.750642630051],
    !₂[0.371177997038, -0.926122835809, 0.067256133609],
    !₂[-0.695900492016, 0.628295297768, 0.347803858539],
    !₂[0.141674551081, 0.909751556304, 0.390231248593],
    !₂[-0.246793237680, 0.220249020673, -0.943707299287],
    !₂[0.740171793073, 0.654902914629, -0.152472584910],
    !₂[-0.495657728822, 0.640710170158, -0.586356456189],
    !₂[-0.620673244169, -0.386939146449, 0.681940481947],
    !₂[0.737247995633, 0.012017930769, 0.675515330895],
    !₂[0.911933564837, -0.065734500314, -0.405038453474],
    !₂[-0.296694228583, 0.046094829666, 0.953859424341],
    !₂[-0.299375424996, -0.378938257905, -0.875659837839],
    !₂[0.661052198974, 0.603785674797, 0.445480469989],
    !₂[-0.889881947939, 0.416901732839, -0.185210863308],
    !₂[0.216719235488, 0.953638709271, -0.208820461519],
    !₂[0.972792508306, 0.181317403387, 0.144217665398]]

/-- The 32 pairs of labels of lines at the least angle, each with the smaller label first. -/
def contacts : List (Fin 17 × Fin 17) :=
  [(0, 5), (0, 7), (0, 8), (0, 15), (1, 3), (1, 4), (1, 11), (1, 12), (2, 3), (2, 7), (2, 15),
   (3, 10), (3, 14), (4, 13), (4, 15), (5, 7), (5, 9), (5, 11), (5, 12), (6, 8), (6, 13),
   (6, 15), (6, 16), (7, 14), (8, 10), (8, 11), (9, 12), (9, 16), (10, 16), (12, 13),
   (13, 16), (14, 16)]

/-! ## Preparations for the proof -/

/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 17) (k : Fin 3) : X₀ i k = (L17.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, L17.table]

/-- For all pairs that are not in the list `contacts`, the absolute value of the inner product in the
table is clearly smaller than the cosine of the least angle (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 17, i < j → (i, j) ∉ contacts →
    |tableInner L17.table i j| + 10 ^ 14 < 816789630879238 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The optimal packing of 17 lines in `ℝ³`.** There is a configuration `X` with the following
properties.

* No 17 lines have a greater least angle than `X`, and 17 lines `Y` have the same least angle
  exactly when they arise from `X` by an orthogonal transformation and a relabelling of the lines.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 16` of the lines and `k` through the coordinates `0, 1, 2`.
* The least angle is `35.2352971930…` degrees, and its cosine lies between `0.816789630879238` and
  `0.816789630879239`.
* Two lines of `X` have the least angle exactly when their pair of labels is in the list
  `contacts` of 32 pairs. -/
theorem optimal_17_lines :
    ∃ X : Fin 17 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      35.2352971930 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 35.2352971931 ∧
      0.816789630879238 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.816789630879239 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := L17.lines17
  -- the pairs with `|⟨X i, X j⟩| = c` are those of the list
  have mem : ∀ i j, i < j → (|inner ℝ (X i) (X j)| = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 816789630879238) (by push_cast; exact lo) card far h
  -- the least angle of `X` is `arccos c`
  have least : leastAngle X = Real.arccos c :=
    least_eq sep (a := 0) (b := 5) (by decide) ((mem 0 5 (by decide)).mpr (by decide))
  have h0 : 0 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastAngle X) = c := by rw [least, Real.cos_arccos (by linarith) h1]
  have degrees := degrees_between (d₁ := 35.2352971930) (d₂ := 35.2352971931)
    (r₁ := 0.614971948936865) (r₂ := 0.6149719489377386) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosSum]) (by norm_num [cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique (a := 0) (b := 5) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; linarith
  · rw [cosine]; linarith
  · rw [IsContact, least, ← mem i j h]
    exact angle_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Lines17

end

#print axioms Lines17.optimal_17_lines
