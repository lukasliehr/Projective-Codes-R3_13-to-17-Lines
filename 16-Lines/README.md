# The optimal packing of 16 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in three-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Take the six axes through
opposite vertices and the ten axes through the centres of opposite faces of a regular icosahedron.
Among all sets of 16 lines through the origin of $\mathbb{R}^3$ these have the greatest possible
least angle, which is

```math
\arccos\sqrt{\frac{5+2\sqrt5}{15}}=37.3773681406\ldots^\circ ,
```

and up to orthogonal transformations they are the only 16 lines with this property.

![The best packing of 16 lines, rotating: 32 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/16-lines.svg)

## Formalized theorem

`optimal_16_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase16.lean](Showcase16.lean), which contains all definitions that the statement uses and
imports only Mathlib.
In it `X` is the configuration of these 16 axes, `contacts` is the list of the 30 pairs of lines at the
least angle, `leastAngle X` is the least angle in radians, and `inDegrees` converts an angle from radians
into degrees.

```lean
theorem optimal_16_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos √((5 + 2 * √5) / 15) ∧
    37.3773681406 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 37.3773681407 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_16_lines` in
[Showcase16_WithProofs.lean](Showcase16_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

The proof in mathematical language is in [AnalyticArguments](AnalyticArguments), the Lean modules of the
proof are described in [LeanCode](LeanCode), and the data of the certificates in
[Certificates](Certificates). The [README](../README.md#building) of the repository gives the commands
that build the case.
