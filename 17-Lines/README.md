# The optimal packing of 17 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in three-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Among all sets of 17 lines
through the origin of $\mathbb{R}^3$ there is one with the greatest possible least angle, and it is
unique up to orthogonal transformations. The least angle is

```math
\arccos 0.816789630879238\ldots=35.2352971930\ldots^\circ .
```

The theorem has a second form. Around each of the 34 points in which the lines meet the unit sphere
draw the spherical cap whose angular radius is half the least angle. These 34 caps have the same
size, and no two of them overlap. So the theorem also determines the largest size of 34 equal caps
that do not overlap and that come in 17 pairs with opposite centres.

![The best packing of 17 lines, rotating: 34 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/17-lines.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{16})$ of 17 unit vectors of $\mathbb{R}^3$. The
vector $y_i$ gives a line through the origin, and $-y_i$ gives the same line. The angle between the
lines of two unit vectors $x$ and $y$ is

```math
\angle(x,y)=\arccos\,|\langle x,y\rangle|\in[0,\pi/2].
```

The *least angle* of the configuration $Y$ is

```math
\theta(Y)=\min_{0\le i\lt j\le 16}\angle(y_i,y_j).
```

The configuration $Y$ is *congruent* to a configuration $Z$ if there are an orthogonal map
$U:\mathbb{R}^3\to\mathbb{R}^3$, a permutation $\sigma$ of the labels $0,\ldots,16$ and signs
$\varepsilon_i\in\lbrace1,-1\rbrace$ with

```math
y_i=\varepsilon_i\,U z_{\sigma(i)}\qquad(i=0,\ldots,16).
```

This means that $U$ maps the 17 lines of $Z$ to the 17 lines of $Y$.

The best configuration is a solution of a system of polynomial equations, and the theorem gives it
by decimals. Let $a_{i,k}$ be the following rational numbers.

| $i$ | $a_{i,0}$ | $a_{i,1}$ | $a_{i,2}$ |
| ---: | ---: | ---: | ---: |
| 0 | $-0.090944577570$ | $-0.675627546389$ | $0.731612262316$ |
| 1 | $0.244310134579$ | $-0.613879629970$ | $-0.750642630051$ |
| 2 | $0.371177997038$ | $-0.926122835809$ | $0.067256133609$ |
| 3 | $-0.695900492016$ | $0.628295297768$ | $0.347803858539$ |
| 4 | $0.141674551081$ | $0.909751556304$ | $0.390231248593$ |
| 5 | $-0.246793237680$ | $0.220249020673$ | $-0.943707299287$ |
| 6 | $0.740171793073$ | $0.654902914629$ | $-0.152472584910$ |
| 7 | $-0.495657728822$ | $0.640710170158$ | $-0.586356456189$ |
| 8 | $-0.620673244169$ | $-0.386939146449$ | $0.681940481947$ |
| 9 | $0.737247995633$ | $0.012017930769$ | $0.675515330895$ |
| 10 | $0.911933564837$ | $-0.065734500314$ | $-0.405038453474$ |
| 11 | $-0.296694228583$ | $0.046094829666$ | $0.953859424341$ |
| 12 | $-0.299375424996$ | $-0.378938257905$ | $-0.875659837839$ |
| 13 | $0.661052198974$ | $0.603785674797$ | $0.445480469989$ |
| 14 | $-0.889881947939$ | $0.416901732839$ | $-0.185210863308$ |
| 15 | $0.216719235488$ | $0.953638709271$ | $-0.208820461519$ |
| 16 | $0.972792508306$ | $0.181317403387$ | $0.144217665398$ |

Let $K$ be the set of the following 32 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,5),\ (0,7),\ (0,8),\ (0,15),\ (1,3),\ (1,4),\ (1,11),\ (1,12),\\
(2,3),\ (2,7),\ (2,15),\ (3,10),\ (3,14),\ (4,13),\ (4,15),\ (5,7),\\
(5,9),\ (5,11),\ (5,12),\ (6,8),\ (6,13),\ (6,15),\ (6,16),\ (7,14),\\
(8,10),\ (8,11),\ (9,12),\ (9,16),\ (10,16),\ (12,13),\ (13,16),\ (14,16).
\end{gathered}
```

## Formalized theorem

**Theorem.** There is a configuration $X=(x_0,\ldots,x_{16})$ of 17 lines with the following
properties:

1. Every configuration $Y$ of 17 lines satisfies $\theta(Y)\le\theta(X)$, with equality if and only
   if $Y$ is congruent to $X$.
2. The coordinates $x_{i,k}$ of the vectors $x_i$ satisfy $|x_{i,k}-a_{i,k}|\le10^{-11}$ for
   $0\le i\le 16$ and $0\le k\le 2$.
3. In degrees, $35.2352971930^\circ\lt\theta(X)\lt35.2352971931^\circ$, and
   $0.816789630879238\le\cos\theta(X)\le0.816789630879239$.
4. For $0\le i\lt j\le16$ the lines of $x_i$ and $x_j$ have the angle $\theta(X)$ if and only if
   $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. The
decimals of the second and third property determine $X$ and $\theta(X)$ up to small errors; the proof
shows that a configuration with these properties exists.

`optimal_17_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase17.lean](Showcase17.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀ i k` is the number $a_{i,k}$, `contacts` is the list of the 32 pairs
of $K$, `leastAngle X` is $\theta(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem optimal_17_lines :
    ∃ X : Fin 17 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      35.2352971930 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 35.2352971931 ∧
      0.816789630879238 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.816789630879239 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The definitions of the terms in it are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 17 → Point` has the members `Y 0`, …, `Y 16`, `‖x‖` is the length
and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of real
numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 17)` that of the permutations of
the labels.

```lean
def IsConfiguration (Y : Fin 17 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

def leastAngle (Y : Fin 17 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

def IsContact (Y : Fin 17 → Point) (i j : Fin 17) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

def Congruent (Y Z : Fin 17 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 17)) (ε : Fin 17 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 17 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_17_lines` in
[Showcase17_WithProofs.lean](Showcase17_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c=\cos\theta(X)=0.8167896308\ldots$ and $c_0=0.8167897$. Let $Y$ be a configuration of 17 lines
with $\theta(Y)\ge\theta(X)$. Then $|\langle y_i,y_j\rangle|\le c\lt c_0$ for $i\ne j$. The proof
shows that $Y$ is congruent to $X$.

* **The 34 points.** The points $\pm y_i$ of the unit sphere form a set of 34 points that is
  invariant under the antipodal map $\tau(x)=-x$. The inner product of two different ones is at most
  $c_0$.
* **No further line.** There are no 18 lines with angles of at least $\arccos c_0$ (see below). Hence
  every point of the sphere has an inner product of more than $c_0$ with one of the 34 points, and
  the convex hull of these points contains the origin in its interior. Its faces are cut into
  triangles, opposite faces in the same way. This gives a triangulation of the sphere that is
  invariant under $\tau$. Opposite edges have the same length. The quotient by $\tau$ is a
  triangulation of the projective plane with 17 vertices, 48 edges and 32 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the hull
  is convex at every edge. Weights for the vertices and for the edges combine these conditions into
  one inequality for a sum over the triangles, in which the term of a triangle depends only on its
  three sides. If the upper bounds of the terms are too small together, then no configuration has
  this triangulation. The terms consist of a few functions of one side. Tables of integers bound
  these functions on a grid, and so the upper bound for a triangle is a finite computation. Opposite
  triangles have the same terms. So a certificate needs one weight for each of the 17 lines and one
  bound for each of the 32 pairs of opposite triangles.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that every vertex has between three and nine neighbours, and that
  three vertices which are joined to each other by edges are the corners of one of the triangles or
  the neighbours of a vertex with three neighbours. The neighbours of a vertex with three neighbours
  have at least five neighbours themselves, and only 22 combinations of their numbers are possible.
  A vertex with four, five or six neighbours is joined to at most one, two or three vertices with four
  neighbours, respectively.
* **A budget for the lengths.** Another inequality of this kind bounds the sum of the lengths of all
  edges from above. The triangles around a vertex with a given number of neighbours need a certain
  total length, and so does a path of edges from a point $x$ to $-x$, whose length is at least
  $\pi$. If disjoint sets of edges in a part of a triangulation need more than the budget, then this
  part does not occur.
* **Small maps.** A small map is a part of a triangulation of the projective plane: a few triangles, and the
  numbers of neighbours of some of their corners. One inequality can show that a small map does not occur in any
  configuration: it has its own weights for the vertices, edges and triangles of the small map, and weights that
  depend only on the numbers of neighbours elsewhere. The proof uses 255,694 small maps that are excluded in
  this way.
* **The search.** By Euler's formula, the numbers of lines with three, four, …, nine neighbours
  satisfy one linear equation. It has 2,530 solutions, and 15 inequalities, with weights that depend
  only on the numbers of neighbours, exclude 2,260 of them. Prices for the neighbourhoods of the
  vertices exclude twelve others. The 258 remaining solutions form three families: the least number of
  neighbours is three in 118 of them, four in 119 and five in 21. For each family one search builds the
  triangulations of the projective plane triangle by triangle, beginning with the triangles around one
  vertex. A partial triangulation is not continued in the following cases: no solution of the
  family has so many vertices with these numbers of neighbours; the lengths exceed the budget; the partial
  triangulation contains one of the excluded neighbourhoods or one of the small maps; or it is not a part of a
  sphere, because a path of known edges leaves a closed path of known edges on one side and comes back to it on
  the other side. If a partial triangulation has been treated before, then it is also used as a small map: every
  triangulation that contains it is already in the list. Lean does not
  trust the program that found the steps of the search: the kernel repeats all of them. They
  are stored in 19.7 million numbers of 64 bits. The
  result is a list of 1,415 triangulations. None of them has a vertex with three neighbours.
* **The other triangulations.** For 793 of the 1,413 triangulations that do not belong to $X$ a single
  inequality, with weights made for the triangulation, shows that no configuration has it. For the
  other 620 the possible lengths of the edges are divided into parts, with one inequality for each
  part, 315,114 in all. The largest of these divisions has 77,707 parts.
* **The triangulations of $X$.** The hull of $X$ has two faces with four corners, up to the antipodal
  map. So the triangulation depends on the choice of diagonals, and up to relabelling there are two
  triangulations. In the same way, 87,223 inequalities show: if $Y$ has one of them, then after a
  relabelling the inner products of $Y$ at the edges are in one of four neighbourhoods of those of $X$.
  Repeated use of the equations for the angles at the vertices shrinks these neighbourhoods, until the
  inner products differ from those of $X$ by at most $9/2000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Seventeen combinations
  of these equations are linear relations between the 48 differences of the inner products at the
  edges. For each of the 32 pairs of lines at the least angle, take two points of these lines that are
  joined by an edge. Their inner product is $\cos\theta(X)$ in $X$, and in $Y$ it is not larger. With this
  the relations force all differences to be zero. So $X$ and $Y$ have the same lengths of the edges,
  and $Y$ is congruent to $X$.
* **No 18 lines.** That there are no 18 lines with angles of at least $\arccos c_0$ has a different
  proof. For 18 unit vectors, certain polynomials in the three inner products of a triple have a
  nonnegative sum over all triples of different vectors: they come from squares of sums, and from
  polynomials that are nonnegative because the inner products are at most $c_0$ in absolute value and
  the determinant of a Gram matrix is not negative. A certificate gives a combination of them whose sum
  is negative for all possible inner products, a contradiction.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the proof in mathematical language.

## Lean entry points

- [Showcase17.lean](Showcase17.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase17_WithProofs.lean](Showcase17_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/L17/Statement.lean](LeanCode/L17/Statement.lean): the theorem in the form of the library,
  `L17.Lines17`, with inner products in place of angles.
  [Lines/LeastAngle.lean](../LeanCode/Lines/LeastAngle.lean) translates it into the statement of the
  showcase file.
- [LeanCode/L17/Proof.lean](LeanCode/L17/Proof.lean): the end of the proof, `L17.lines17`.
- [LeanCode/L17/Ref.lean](LeanCode/L17/Ref.lean): the best configuration exists, `L17.exists_X`.
- [Lines/GeoAnti.lean](../LeanCode/Lines/GeoAnti.lean): the convex hull as a triangulation that is
  invariant under the antipodal map, `Lines.exists_hullA`.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Metric.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound the
  functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/L17/More.lean](LeanCode/L17/More.lean): every vertex has between three and nine neighbours
  (`L17.degrees`), closed paths of three edges (`L17.clique3`), and the neighbours of a vertex with
  three neighbours (`L17.tip`). [LeanCode/L17/Fours.lean](LeanCode/L17/Fours.lean): the vertices with
  four neighbours, `L17.Fours.neighbours`.
- [LeanCode/L17/Budget.lean](LeanCode/L17/Budget.lean), [LeanCode/L17/SparseL.lean](LeanCode/L17/SparseL.lean)
  and [Lines/GenLen.lean](../LeanCode/Lines/GenLen.lean): the budget for the lengths, `Rows.Budget17.budget`,
  and the parts of a triangulation that exceed it, `L17.Gen.exits_sound`.
- [LeanCode/L17/Classes.lean](LeanCode/L17/Classes.lean): the solutions of Euler's equation,
  `L17.classes`.
- [Lines/ForbidOk.lean](../LeanCode/Lines/ForbidOk.lean) and
  [Lines/ForbidG9.lean](../LeanCode/Lines/ForbidG9.lean): an accepted inequality excludes a small map
  (`Lines.Forbid.rowOK_sound`, `Lines.Forbid.G.blkG_sound`).
- [Lines/GenStep.lean](../LeanCode/Lines/GenStep.lean): the steps of the search are sound (`Lines.Gen.runs_ok`).
  Its ends: [Lines/SrchFam.lean](../LeanCode/Lines/SrchFam.lean) (no solution of the family,
  `Lines.Gen.fit_fam`), [Lines/GenLen.lean](../LeanCode/Lines/GenLen.lean) (the budget),
  [Lines/GenForbidF.lean](../LeanCode/Lines/GenForbidF.lean) (a small map, `Lines.Forbid.exitNF_sound`),
  [Lines/SrchCyc.lean](../LeanCode/Lines/SrchCyc.lean) (not a part of a sphere, `Lines.Gen.ex_cyc`) and
  [Lines/SrchDone.lean](../LeanCode/Lines/SrchDone.lean) (treated before, `Lines.Gen.done_tab`).
- [LeanCode/L17/Fm3.lean](LeanCode/L17/Fm3.lean), [Fm4.lean](LeanCode/L17/Fm4.lean) and
  [Fm5.lean](LeanCode/L17/Fm5.lean): the searches for the three families.
  [LeanCode/L17/Gen.lean](LeanCode/L17/Gen.lean): the result for 17 lines, `L17.Gen.search`.
- [Lines/CertPair.lean](../LeanCode/Lines/CertPair.lean): a triangulation is excluded by one
  inequality (`Lines.Pair.one_sound`).
  [Lines/CertPairTree.lean](../LeanCode/Lines/CertPairTree.lean): the division of the possible lengths
  into parts (`Lines.Pair.into_of_run`).
- [LeanCode/L17/COut.lean](LeanCode/L17/COut.lean): the other triangulations are excluded
  (`L17.COut.out`). [LeanCode/L17/CEnd0.lean](LeanCode/L17/CEnd0.lean) and
  [LeanCode/L17/CEnd1.lean](LeanCode/L17/CEnd1.lean): the two triangulations of $X$ lead to the
  neighbourhoods of $X$ (`L17.fin0`, `L17.fin1`).
- [LeanCode/L17/Region0.lean](LeanCode/L17/Region0.lean) to
  [LeanCode/L17/Region3.lean](LeanCode/L17/Region3.lean): the neighbourhoods shrink (`L17.IsX.region0`, …).
  [LeanCode/L17/Loc.lean](LeanCode/L17/Loc.lean): uniqueness in the last neighbourhood,
  `L17.IsX.local_unique0`, from the general theorem `Lines.LocK.unique_lines` in
  [Lines/Loc.lean](../LeanCode/Lines/Loc.lean).
- [LeanCode/L17/None18.lean](LeanCode/L17/None18.lean): there are no 18 lines with angles of at least
  $\arccos c_0$, `L17.none18`, from [Lines/TripleEnd.lean](../LeanCode/Lines/TripleEnd.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions in
  the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase17.lean](Showcase17.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase17_WithProofs.lean](Showcase17_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The readable Lean modules of the case: the statement, the parts of the proof for 17 lines, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 5310 further Lean modules in 15 compressed archives, together with the 1,419 data files that they read. `unpack.py` writes them into `LeanCode`. |
| [Visualization](Visualization) | The animation above, an SVG file, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 17
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase17 Showcase17_WithProofs
```

unpack the data modules of this case and of the common library, and compile the two showcase files
with everything that they import. `Showcase17.lean` produces one expected `sorry` warning. The other
warnings concern a deprecated tactic name, large exponents and an unused name. `unpack.py` compares
all modules with the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is
the number of modules that are compiled at a time. With the option `--log-level=warning` Lake shows
warnings and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name
a file of the compiler: they come from the part of Lean that translates definitions into executable
code, which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks
the numbers themselves, and the build ends without an error.

The proof consists of 5665 modules on top of Mathlib. The build took 40 hours of CPU time,
and no process needed more than 10.3 GB of memory (the compiled files that it maps into its memory are
included). The compiled files take 5.8 GB of disk space. The program `leanchecker` of Lean has sent
the compiled modules through the kernel once more and accepted all of them; the times of the single modules
add up to 44 hours. These figures were measured on a server that ran other jobs.

## The reference proof

The configuration was found numerically by Conway, Hardin and Sloane in their
[study of packings in Grassmannian spaces](https://arxiv.org/abs/math/0208004) (1996). An earlier
computer-assisted proof of the theorem, with programs that verify its own certificates, preceded the
formalization. The plan of the Lean proof is taken from there: the triangulation that is
invariant under the antipodal map, the inequality for a triangulation, with weights that take the
convexity at the edges into account, the reduction to finitely many triangulations of the projective
plane, and the comparison near the configuration $X$.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. There, a program for the generation of graphs lists the triangulations of
the projective plane. Here the search in the kernel takes the place of this list. The separate search for the
largest term of every triangle is replaced by tables that are common to all triangles. All weights are new.
