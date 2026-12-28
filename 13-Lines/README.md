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

The theorem has a second form. Around each of the 26 points in which the lines meet the unit sphere
draw the spherical cap whose angular radius is half the least angle. These 26 caps have the same
size, and no two of them overlap. So the theorem also determines the largest size of 26 equal caps
that do not overlap and that come in 13 pairs with opposite centres.

![The best packing of 13 lines, rotating: 26 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/13-lines.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{12})$ of 13 unit vectors of $\mathbb{R}^3$. The
vector $y_i$ gives a line through the origin, and $-y_i$ gives the same line. The angle between the
lines of two unit vectors $x$ and $y$ is

```math
\angle(x,y)=\arccos\,|\langle x,y\rangle|\in[0,\pi/2].
```

The *least angle* of the configuration $Y$ is

```math
\theta(Y)=\min_{0\le i\lt j\le 12}\angle(y_i,y_j).
```

The configuration $Y$ is *congruent* to a configuration $Z$ if there are an orthogonal map
$U:\mathbb{R}^3\to\mathbb{R}^3$, a permutation $\sigma$ of the labels $0,\ldots,12$ and signs
$\varepsilon_i\in\lbrace1,-1\rbrace$ with

```math
y_i=\varepsilon_i\,U z_{\sigma(i)}\qquad(i=0,\ldots,12).
```

This means that $U$ maps the 13 lines of $Z$ to the 13 lines of $Y$.

Let $c$ be the solution of the equation

```math
c^5+13c^4+42c^3+42c^2-75c+9=0,\qquad 0.71\lt c\lt1, \tag{1}
```

and let

```math
u=\sqrt{\frac{568-281c-293c^2-91c^3-7c^4}{32}},\qquad
v=\sqrt{\frac{59+138c+60c^2+14c^3+c^4}{64}} .
```

The configuration $X(c)=(x_0,\ldots,x_{12})$ consists of the vectors

```math
x_i=\Big(\frac{p_i(c)}{72},\ \frac{u\,q_i(c)}{144},\ \frac{v\,r_i(c)}{48}\Big)\qquad(i=0,\ldots,12)
```

with the following polynomials.

| $i$ | $p_i(c)$ | $q_i(c)$ | $r_i(c)$ |
| ---: | --- | --- | --- |
| 0 | $162c - 126c^2 - 90c^3 - 18c^4$ | $-288 + 2520c - 1584c^2 - 1224c^3 - 288c^4$ | $42 - 18c - 18c^2 - 6c^3$ |
| 1 | $-99 + 252c - 90c^2 - 36c^3 - 3c^4$ | $-108 + 1044c - 900c^2 - 468c^3 - 48c^4$ | $0$ |
| 2 | $54 - 54c + 18c^2 + 6c^3$ | $45 - 216c + 126c^2 + 48c^3 - 3c^4$ | $-21 - 18c + 12c^2 + 10c^3 + c^4$ |
| 3 | $36 + 72c - 72c^2 - 48c^3 - 12c^4$ | $-243 + 1818c - 1152c^2 - 834c^3 - 213c^4$ | $9 + 12c + 6c^2 + 4c^3 + c^4$ |
| 4 | $-36 - 72c + 72c^2 + 48c^3 + 12c^4$ | $243 - 1818c + 1152c^2 + 834c^3 + 213c^4$ | $9 + 12c + 6c^2 + 4c^3 + c^4$ |
| 5 | $-72c$ | $9 - 144c + 54c^2 + 72c^3 + 9c^4$ | $-48 + 48c$ |
| 6 | $72c$ | $9 + 162c - 216c^2 - 90c^3 - 9c^4$ | $-33 + 30c + 24c^2 + 10c^3 + c^4$ |
| 7 | $162c - 126c^2 - 90c^3 - 18c^4$ | $-288 + 2520c - 1584c^2 - 1224c^3 - 288c^4$ | $-42 + 18c + 18c^2 + 6c^3$ |
| 8 | $54 - 54c + 18c^2 + 6c^3$ | $45 - 216c + 126c^2 + 48c^3 - 3c^4$ | $21 + 18c - 12c^2 - 10c^3 - c^4$ |
| 9 | $54 - 102c - 18c^2 + 6c^3 + 4c^4$ | $72 - 852c + 540c^2 + 372c^3 + 92c^4$ | $0$ |
| 10 | $72c$ | $-9 + 144c - 54c^2 - 72c^3 - 9c^4$ | $-48 + 48c$ |
| 11 | $-72c$ | $-9 - 162c + 216c^2 + 90c^3 + 9c^4$ | $-33 + 30c + 24c^2 + 10c^3 + c^4$ |
| 12 | $72$ | $0$ | $0$ |

These vectors have the length 1. Let $K$ be the set of the following 25 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,1),\ (0,2),\ (0,3),\ (0,9),\ (1,6),\ (1,7),\ (1,11),\ (2,3),\ (2,4),\\
(2,11),\ (3,5),\ (3,8),\ (4,7),\ (4,8),\ (4,10),\ (5,9),\ (5,12),\ (6,8),\\
(6,11),\ (6,12),\ (7,8),\ (7,9),\ (9,10),\ (10,12),\ (11,12).
\end{gathered}
```

## Formalized theorem

**Theorem.** There is a solution $c$ of equation (1) such that the configuration $X=X(c)$ has the
following properties:

1. Every configuration $Y$ of 13 lines satisfies $\theta(Y)\le\theta(X)$, with equality if and only
   if $Y$ is congruent to $X$.
2. The least angle of $X$ is $\theta(X)=\arccos c$, and $0.768137376314584\lt c\lt0.768137376314585$.
3. In degrees, $39.8130797507^\circ\lt\theta(X)\lt39.8130797508^\circ$.
4. For $0\le i\lt j\le12$ the lines of $x_i$ and $x_j$ have the angle $\theta(X)$ if and only if
   $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. The
first two properties also determine the number $c$: it is the cosine of the greatest least angle.

`optimal_13_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase13.lean](Showcase13.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `IsRoot c` says that $c$ satisfies (1), `X c` is the configuration
$X(c)$, `contacts` is the list of the 25 pairs of $K$, `leastAngle (X c)` is $\theta(X)$ in radians,
and `inDegrees` converts an angle from radians into degrees.

```lean
theorem optimal_13_lines :
    ∃ c : ℝ, IsRoot c ∧
      IsUniqueMaximizer (X c) ∧
      leastAngle (X c) = Real.arccos c ∧
      0.768137376314584 < c ∧ c < 0.768137376314585 ∧
      39.8130797507 < inDegrees (leastAngle (X c)) ∧ inDegrees (leastAngle (X c)) < 39.8130797508 ∧
      ∀ i j, i < j → (IsContact (X c) i j ↔ (i, j) ∈ contacts)
```

The definitions of the terms in it are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 13 → Point` has the members `Y 0`, …, `Y 12`, `‖x‖` is the length
and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of real
numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 13)` that of the permutations of
the labels.

```lean
def IsConfiguration (Y : Fin 13 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

def leastAngle (Y : Fin 13 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

def IsContact (Y : Fin 13 → Point) (i j : Fin 13) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

def Congruent (Y Z : Fin 13 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 13)) (ε : Fin 13 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 13 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

def IsRoot (c : ℝ) : Prop :=
  0.71 < c ∧ c < 1 ∧ c ^ 5 + 13 * c ^ 4 + 42 * c ^ 3 + 42 * c ^ 2 - 75 * c + 9 = 0

def X (c : ℝ) (i : Fin 13) : Point :=
  !₂[x c i / 72, u c * y c i / 144, v c * z c i / 48]
```

The functions `x`, `y` and `z` contain the polynomials $p_i$, $q_i$ and $r_i$, and `u` and `v` are the two
square roots.

<table><tr><td>

**Dependencies:** The proof of `optimal_13_lines` in
[Showcase13_WithProofs.lean](Showcase13_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c=\cos\theta(X)=0.7681373763\ldots$ and $c_0=0.7681374$. Let $Y$ be a configuration of 13 lines
with $\theta(Y)\ge\theta(X)$. Then $|\langle y_i,y_j\rangle|\le c\lt c_0$ for $i\ne j$. The proof
shows that $Y$ is congruent to $X$.

* **The 26 points.** The points $\pm y_i$ of the unit sphere form a set of 26 points that is
  invariant under the antipodal map $\tau(x)=-x$. The inner product of two different ones is at most
  $c_0$.
* **No further line.** There are no 14 lines with angles of at least $\arccos c_0$ (see below). Hence
  every point of the sphere has an inner product of more than $c_0$ with one of the 26 points, and
  the convex hull of these points contains the origin in its interior. Its faces are cut into
  triangles, opposite faces in the same way. This gives a triangulation of the sphere that is
  invariant under $\tau$. Opposite edges have the same length. The quotient by $\tau$ is a
  triangulation of the projective plane with 13 vertices, 36 edges and 24 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the hull
  is convex at every edge. Weights for the vertices and for the edges combine these conditions into
  one inequality for a sum over the triangles, in which the term of a triangle depends only on its
  three sides. If the upper bounds of the terms are too small together, then no configuration has
  this triangulation. The terms consist of a few functions of one side. Tables of integers bound
  these functions on a grid, and so the upper bound for a triangle is a finite computation. Opposite
  triangles have the same terms. So a certificate needs one weight for each of the 13 lines and one
  bound for each of the 24 pairs of opposite triangles.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that every vertex has between three and nine neighbours, and that
  three vertices which are joined to each other by edges are the corners of one of the triangles or
  the neighbours of a vertex with three neighbours. The neighbours of a vertex with three neighbours
  have at least five neighbours themselves, and only 20 combinations of their numbers are possible. A
  vertex with four, five or six neighbours is joined to at most one, two or three vertices with four
  neighbours, respectively.
* **A budget for the lengths.** Another inequality of this kind bounds the sum of the lengths of all
  edges from above. The triangles around a vertex with a given number of neighbours need a certain
  total length, and so does a path of edges from a point $x$ to $-x$, whose length is at least
  $\pi$. If disjoint sets of edges in a part of a triangulation need more than the budget, then this
  part does not occur.
* **Small maps.** A small map is a part of a triangulation of the projective plane: a few triangles, and the
  numbers of neighbours of some of their corners. One inequality can show that a small map does not occur in any
  configuration: it has its own weights for the vertices, edges and triangles of the small map, and weights that
  depend only on the numbers of neighbours elsewhere. The proof uses 4,508 small maps that are excluded in
  this way.
* **The search.** By Euler's formula, the numbers of lines with three, four, …, nine neighbours
  satisfy one linear equation. It has 813 solutions, and 15 inequalities, with weights that depend
  only on the numbers of neighbours, exclude 667 of them. Prices for the neighbourhoods of the
  vertices exclude two others. The 144 remaining solutions form three families: the least number of
  neighbours is three in 70 of them, four in 64 and five in 10. For each family one search builds the
  triangulations of the projective plane triangle by triangle. It starts with the triangles around a
  vertex with the least number of neighbours, for each of the 544 possible cyclic lists of the numbers of
  neighbours around it. A partial triangulation is not continued in the following cases: no solution of the
  family has so many vertices with these numbers of neighbours; the lengths exceed the budget; the partial
  triangulation contains one of the excluded neighbourhoods or one of the small maps; or it is not a part of a
  sphere, because a path of known edges leaves a closed path of known edges on one side and comes back to it on
  the other side. If a partial triangulation has been treated before, then it is also used as a small map: every
  triangulation that contains it is already in the list. Lean does not
  trust the program that found the steps of the search: the kernel repeats all of them. They are
  stored in 571,340 numbers of 64 bits. The
  result is a list of 195 triangulations, one of which is that of $X$.
* **The other triangulations.** For 84 of the 194 other triangulations a single
  inequality, with weights made for the triangulation, shows that no configuration has it. For the
  other 110 the possible lengths of the edges are divided into parts, with one inequality for
  each part, 28,922 in all. The largest of these divisions has 9,619 parts.
* **The triangulation of $X$.** In the same way, 3,787 inequalities show: if $Y$ has the
  triangulation of $X$, then after a relabelling the inner products of $Y$ at the edges differ from
  those of $X$ by at most $127/4000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Twelve
  combinations of these equations are linear relations between the 36 differences of the inner
  products at the edges. For each of the 25 pairs of lines at the least angle, take two points of
  these lines that are joined by an edge. Their inner product is $c$ in $X$, and in $Y$ it is not
  larger. With this the relations force all differences to be zero. So $X$ and $Y$ have the same
  lengths of the edges, and $Y$ is congruent to $X$.
* **No 14 lines.** That there are no 14 lines with angles of at least $\arccos c_0$ has a proof of
  the same form. The greatest possible least angle of 14 lines is smaller by about one degree, and so
  this proof is much shorter: a search leaves seven triangulations of the projective plane with 14
  vertices, and one inequality excludes each of them. It uses in the same way that there are no 15
  lines with a slightly smaller angle, and this that there are no 16 lines with a still smaller one,
  which one inequality shows. The theorems about 14, 15 or 16 lines are not used.

The symmetry of $X$ is not assumed. It is a consequence of the theorem.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the proof in mathematical language.

## Lean entry points

- [Showcase13.lean](Showcase13.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase13_WithProofs.lean](Showcase13_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/L13/Statement.lean](LeanCode/L13/Statement.lean): the theorem in the form of the library,
  `L13.Lines13`, with inner products in place of angles.
  [Lines/LeastAngle.lean](../LeanCode/Lines/LeastAngle.lean) translates it into the statement of the
  showcase file.
- [LeanCode/L13/Proof.lean](LeanCode/L13/Proof.lean): the end of the proof, `L13.lines13`.
- [LeanCode/L13/Ref.lean](LeanCode/L13/Ref.lean): the equation for $c$ has a solution
  (`L13.exists_root`), and the inner products of the vectors of $X$ (`L13.Root.isX`).
- [Lines/GeoAnti.lean](../LeanCode/Lines/GeoAnti.lean): the convex hull as a triangulation that is
  invariant under the antipodal map, `Lines.exists_hullA`.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Metric.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound the
  functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/L13/More.lean](LeanCode/L13/More.lean): every vertex has between three and nine neighbours
  (`L13.degrees`), closed paths of three edges (`L13.clique3`), and the neighbours of a vertex with
  three neighbours (`L13.tip`). [LeanCode/L13/Fours.lean](LeanCode/L13/Fours.lean): the vertices with
  four neighbours, `L13.Fours.neighbours`.
- [LeanCode/L13/Budget.lean](LeanCode/L13/Budget.lean), [LeanCode/L13/SparseL.lean](LeanCode/L13/SparseL.lean)
  and [Lines/GenLen.lean](../LeanCode/Lines/GenLen.lean): the budget for the lengths, `Rows.Budget13.budget`,
  and the parts of a triangulation that exceed it, `L13.Gen.exits_sound`.
- [LeanCode/L13/Classes.lean](LeanCode/L13/Classes.lean): the solutions of Euler's equation,
  `L13.classes`.
- [Lines/ForbidOk.lean](../LeanCode/Lines/ForbidOk.lean) and
  [Lines/ForbidG9.lean](../LeanCode/Lines/ForbidG9.lean): an accepted inequality excludes a small map
  (`Lines.Forbid.rowOK_sound`, `Lines.Forbid.G.blkG_sound`).
- [Lines/GenStep.lean](../LeanCode/Lines/GenStep.lean): the steps of the search are sound (`Lines.Gen.runs_ok`).
  Its ends: [Lines/SrchFam.lean](../LeanCode/Lines/SrchFam.lean) (no solution of the family,
  `Lines.Gen.fit_fam`), [Lines/GenLen.lean](../LeanCode/Lines/GenLen.lean) (the budget),
  [Lines/GenForbidF.lean](../LeanCode/Lines/GenForbidF.lean) (a small map, `Lines.Forbid.exitNF_sound`),
  [Lines/SrchCyc.lean](../LeanCode/Lines/SrchCyc.lean) (not a part of a sphere, `Lines.Gen.ex_cyc`) and
  [Lines/SrchDone.lean](../LeanCode/Lines/SrchDone.lean) (treated before, `Lines.Gen.done_tab`).
- [LeanCode/L13/Fm3.lean](LeanCode/L13/Fm3.lean), [Fm4.lean](LeanCode/L13/Fm4.lean) and
  [Fm5.lean](LeanCode/L13/Fm5.lean): the searches for the three families.
  [LeanCode/L13/Gen.lean](LeanCode/L13/Gen.lean): the result for 13 lines, `L13.Gen.search`.
- [Lines/CertPair.lean](../LeanCode/Lines/CertPair.lean): a triangulation is excluded by one
  inequality (`Lines.Pair.one_sound`).
  [Lines/CertPairTree.lean](../LeanCode/Lines/CertPairTree.lean): the division of the possible lengths
  into parts (`Lines.Pair.into_of_run`).
- [LeanCode/L13/COut.lean](LeanCode/L13/COut.lean): the other triangulations are excluded
  (`L13.COut.out`). [LeanCode/L13/CEnd.lean](LeanCode/L13/CEnd.lean): the triangulation of $X$ leads
  to the neighbourhood of $X$ (`L13.CEnd.near`).
- [LeanCode/L13/Loc.lean](LeanCode/L13/Loc.lean): uniqueness in this neighbourhood,
  `L13.IsX.local_unique`, from the general theorem `Lines.LocK.unique_lines` in
  [Lines/Loc.lean](../LeanCode/Lines/Loc.lean).
- [LeanCode/L13/None14.lean](LeanCode/L13/None14.lean): there are no 14 lines with angles of at least
  $\arccos c_0$, `L13.no14`. It uses `L14.no15` in
  [Shared/L14/None15.lean](../LeanCode/Shared/L14/None15.lean) and `L15.none16` in
  [Shared/L15/More.lean](../LeanCode/Shared/L15/More.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions in
  the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase13.lean](Showcase13.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase13_WithProofs.lean](Showcase13_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The readable Lean modules of the case: the statement, the parts of the proof for 13 lines, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 1075 further Lean modules in 7 compressed archives, together with the 352 data files that they read. `unpack.py` writes them into `LeanCode`. |
| [Visualization](Visualization) | The animation above, an SVG file, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository, together with the facts about 14 and 15 lines that the proof uses
(library `Shared`).

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 13
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase13 Showcase13_WithProofs
```

unpack the data modules of this case and of the common library, and compile the two showcase files
with everything that they import. `Showcase13.lean` produces one expected `sorry` warning. The other
warnings concern a deprecated tactic name, large exponents and an unused name. `unpack.py` compares
all modules with the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is
the number of modules that are compiled at a time. With the option `--log-level=warning` Lake shows
warnings and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name
a file of the compiler: they come from the part of Lean that translates definitions into executable
code, which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks
the numbers themselves, and the build ends without an error.

The proof consists of 1457 modules on top of Mathlib. The build took 3.1 hours of CPU time,
and no process needed more than 7.8 GB of memory (the compiled files that it maps into its memory are
included). The compiled files take 1.3 GB of disk space. The program `leanchecker` of Lean has sent
the compiled modules through the kernel once more and accepted all of them; the times of the single modules
add up to 5.9 hours. These figures were measured on a server that ran other jobs.

## The reference proof

The configuration was found numerically by Conway, Hardin and Sloane in their
[study of packings in Grassmannian spaces](https://arxiv.org/abs/math/0208004) (1996). An earlier
computer-assisted proof of the theorem, with programs that verify its own certificates, preceded the
formalization. The plan of the Lean proof is taken from there: the triangulation that is
invariant under the antipodal map, the inequality for a triangulation, with weights that take the
convexity at the edges into account, the reduction to finitely many triangulations of the projective
plane, and the comparison near the configuration $X$.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. There, a program for the generation of graphs lists about 1.1 million triangulations of
the projective plane, and those with 296 possible lists of the numbers of neighbours are kept. Here
the search in the kernel takes the place of this list. There are no 14 lines at the angle
$\arccos c_0$: the reference proof derives this from an inequality for three points and polynomials,
and here a small search with the same checkers shows it. The separate search for the largest term of
every triangle is replaced by tables that are common to all triangles. All weights are new.
