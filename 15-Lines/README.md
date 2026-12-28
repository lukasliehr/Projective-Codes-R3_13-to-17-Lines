# The optimal packing of 15 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in three-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Among all sets of 15 lines
through the origin of $\mathbb{R}^3$ there is one with the greatest possible least angle, and it is
unique up to orthogonal transformations. The 15 lines meet the unit sphere in the vertices of three
regular pentagons, which lie on circles of latitude, and in the opposite points. The least angle is

```math
\arccos 0.786558571135581307\ldots=38.1349423120\ldots^\circ .
```

![The best packing of 15 lines, rotating: 30 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/15-lines.svg)

## Formalized theorem

`optimal_15_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase15.lean](Showcase15.lean), which contains all definitions that the statement uses and
imports only Mathlib.
In it `IsRoot c` says that $c$ lies in an interval of the length $10^{-18}$ and satisfies the equation that
determines it, `X c` is the configuration of the three pentagons for this number $c$, `contacts` is the
list of the 30 pairs of lines at the least angle, `leastAngle (X c)` is the least angle in radians, and
`inDegrees` converts an angle from radians into degrees.

```lean
theorem optimal_15_lines :
    ∃ c : ℝ, IsRoot c ∧
      IsUniqueMaximizer (X c) ∧
      leastAngle (X c) = arccos c ∧
      38.1349423120 < inDegrees (leastAngle (X c)) ∧ inDegrees (leastAngle (X c)) < 38.1349423121 ∧
      ∀ i j, i < j → (IsContact (X c) i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_15_lines` in
[Showcase15_WithProofs.lean](Showcase15_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

The proof in mathematical language is in [AnalyticArguments](AnalyticArguments), the Lean modules of the
proof are described in [LeanCode](LeanCode), and the data of the certificates in
[Certificates](Certificates). The [README](../README.md#building) of the repository gives the commands
that build the case.
