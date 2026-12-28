# The optimal packing of 13 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in three-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Among all sets of 13 lines
through the origin of $\mathbb{R}^3$ there is one with the greatest possible least angle, and it is
unique up to orthogonal transformations. The least angle is

```math
\arccos 0.768137376314584\ldots=39.8130797507\ldots^\circ ,
```

and its cosine is a root of the polynomial $c^5+13c^4+42c^3+42c^2-75c+9$. A rotation by $180^\circ$
maps the set of the 13 lines to itself.

![The best packing of 13 lines, rotating: 26 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/13-lines.svg)

## Formalized theorem

`optimal_13_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase13.lean](Showcase13.lean), which contains all definitions that the statement uses and
imports only Mathlib.
In it `IsRoot c` says that $c$ is the root of this polynomial between $0.71$ and $1$, `X c` is the best
configuration, whose coordinates the file gives in terms of $c$, `contacts` is the list of the 25 pairs of
lines at the least angle, `leastAngle (X c)` is the least angle in radians, and `inDegrees` converts an
angle from radians into degrees.

```lean
theorem optimal_13_lines :
    ∃ c : ℝ, IsRoot c ∧
      IsUniqueMaximizer (X c) ∧
      leastAngle (X c) = Real.arccos c ∧
      0.768137376314584 < c ∧ c < 0.768137376314585 ∧
      39.8130797507 < inDegrees (leastAngle (X c)) ∧ inDegrees (leastAngle (X c)) < 39.8130797508 ∧
      ∀ i j, i < j → (IsContact (X c) i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_13_lines` in
[Showcase13_WithProofs.lean](Showcase13_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

The proof in mathematical language is in [AnalyticArguments](AnalyticArguments), the Lean modules of the
proof are described in [LeanCode](LeanCode), and the data of the certificates in
[Certificates](Certificates). The [README](../README.md#building) of the repository gives the commands
that build the case.
