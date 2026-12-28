# The optimal packing of 14 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in three-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Among all sets of 14 lines
through the origin of $\mathbb{R}^3$ there is one with the greatest possible least angle, and it is
unique up to orthogonal transformations. The least angle is

```math
\arccos 0.780622192785236\ldots=38.6824218627\ldots^\circ .
```

The theorem has a second form. Around each of the 28 points in which the lines meet the unit sphere
draw the spherical cap whose angular radius is half the least angle. These 28 caps have the same
size, and no two of them overlap. So the theorem also determines the largest size of 28 equal caps
that do not overlap and that come in 14 pairs with opposite centres.

![The best packing of 14 lines, rotating: 28 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/14-lines.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{13})$ of 14 unit vectors of $\mathbb{R}^3$. The
vector $y_i$ gives a line through the origin, and $-y_i$ gives the same line. The angle between the
lines of two unit vectors $x$ and $y$ is

```math
\angle(x,y)=\arccos\,|\langle x,y\rangle|\in[0,\pi/2].
```

The *least angle* of the configuration $Y$ is

```math
\theta(Y)=\min_{0\le i\lt j\le 13}\angle(y_i,y_j).
```

The configuration $Y$ is *congruent* to a configuration $Z$ if there are an orthogonal map
$U:\mathbb{R}^3\to\mathbb{R}^3$, a permutation $\sigma$ of the labels $0,\ldots,13$ and signs
$\varepsilon_i\in\lbrace1,-1\rbrace$ with

```math
y_i=\varepsilon_i\,U z_{\sigma(i)}\qquad(i=0,\ldots,13).
```

This means that $U$ maps the 14 lines of $Z$ to the 14 lines of $Y$.

The best configuration is a solution of a system of polynomial equations, and the theorem gives it
by decimals. Let $a_{i,k}$ be the following rational numbers.

| $i$ | $a_{i,0}$ | $a_{i,1}$ | $a_{i,2}$ |
| ---: | ---: | ---: | ---: |
| 0 | $-0.617988284571$ | $-0.464883723535$ | $-0.634013882912$ |
| 1 | $-0.186440862588$ | $-0.463233748707$ | $0.866403081029$ |
| 2 | $0.744072179751$ | $-0.660003835088$ | $0.103689579949$ |
| 3 | $-0.921651762741$ | $-0.384675150218$ | $-0.050823784212$ |
| 4 | $0.275629047122$ | $0.001791757004$ | $0.961262408497$ |
| 5 | $-0.546286091292$ | $0.091852547296$ | $0.832547065346$ |
| 6 | $-0.053760026640$ | $0.952182614438$ | $-0.300762577955$ |
| 7 | $0.936601319641$ | $-0.174582147686$ | $-0.303807573565$ |
| 8 | $-0.872943410550$ | $0.124518776584$ | $-0.471661824038$ |
| 9 | $0.362232053321$ | $0.907480086271$ | $0.212762385230$ |
| 10 | $-0.440712543166$ | $0.578007798857$ | $-0.686789224403$ |
| 11 | $0.292158717521$ | $-0.902911505057$ | $-0.315268294969$ |
| 12 | $-0.565454441492$ | $-0.726183331316$ | $0.391048646483$ |
| 13 | $0.069674505756$ | $-0.551846796126$ | $-0.831029829100$ |

Let $K$ be the set of the following 26 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,3),\ (0,4),\ (0,8),\ (0,9),\ (1,4),\ (1,5),\ (1,10),\ (1,12),\\
(2,7),\ (2,8),\ (2,10),\ (2,11),\ (3,7),\ (3,8),\ (3,12),\ (4,10),\\
(4,13),\ (5,7),\ (5,13),\ (6,9),\ (6,10),\ (6,11),\ (8,10),\ (9,11),\\
(9,12),\ (11,13).
\end{gathered}
```

## Formalized theorem

**Theorem.** There is a configuration $X=(x_0,\ldots,x_{13})$ of 14 lines with the following
properties:

1. Every configuration $Y$ of 14 lines satisfies $\theta(Y)\le\theta(X)$, with equality if and only
   if $Y$ is congruent to $X$.
2. The coordinates $x_{i,k}$ of the vectors $x_i$ satisfy $|x_{i,k}-a_{i,k}|\le10^{-11}$ for
   $0\le i\le 13$ and $0\le k\le 2$.
3. In degrees, $38.6824218627^\circ\lt\theta(X)\lt38.6824218628^\circ$, and
   $0.780622192785236\le\cos\theta(X)\le0.780622192785237$.
4. For $0\le i\lt j\le13$ the lines of $x_i$ and $x_j$ have the angle $\theta(X)$ if and only if
   $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. The
decimals of the second and third property determine $X$ and $\theta(X)$ up to small errors; the proof
shows that a configuration with these properties exists.

`optimal_14_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase14.lean](Showcase14.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀ i k` is the number $a_{i,k}$, `contacts` is the list of the 26 pairs
of $K$, `leastAngle X` is $\theta(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem optimal_14_lines :
    ∃ X : Fin 14 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      38.6824218627 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 38.6824218628 ∧
      0.780622192785236 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.780622192785237 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The definitions of the terms in it are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 14 → Point` has the members `Y 0`, …, `Y 13`, `‖x‖` is the length
and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of real
numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 14)` that of the permutations of
the labels.

```lean
def IsConfiguration (Y : Fin 14 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

def leastAngle (Y : Fin 14 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

def IsContact (Y : Fin 14 → Point) (i j : Fin 14) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

def Congruent (Y Z : Fin 14 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 14)) (ε : Fin 14 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 14 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_14_lines` in
[Showcase14_WithProofs.lean](Showcase14_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c=\cos\theta(X)=0.7806221927\ldots$ and $c_0=0.7806222$. Let $Y$ be a configuration of 14 lines
with $\theta(Y)\ge\theta(X)$. Then $|\langle y_i,y_j\rangle|\le c\lt c_0$ for $i\ne j$. The proof
shows that $Y$ is congruent to $X$.

* **The 28 points.** The points $\pm y_i$ of the unit sphere form a set of 28 points that is
  invariant under the antipodal map $\tau(x)=-x$. The inner product of two different ones is at most
  $c_0$.
* **No further line.** There are no 15 lines with angles of at least $\arccos c_0$ (see below). Hence
  every point of the sphere has an inner product of more than $c_0$ with one of the 28 points, and
  the convex hull of these points contains the origin in its interior. Its faces are cut into
  triangles, opposite faces in the same way. This gives a triangulation of the sphere that is
  invariant under $\tau$. Opposite edges have the same length. The quotient by $\tau$ is a
  triangulation of the projective plane with 14 vertices, 39 edges and 26 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the hull
  is convex at every edge. Weights for the vertices and for the edges combine these conditions into
  one inequality for a sum over the triangles, in which the term of a triangle depends only on its
  three sides. If the upper bounds of the terms are too small together, then no configuration has
  this triangulation. The terms consist of a few functions of one side. Tables of integers bound
  these functions on a grid, and so the upper bound for a triangle is a finite computation. Opposite
  triangles have the same terms. So a certificate needs one weight for each of the 14 lines and one
  bound for each of the 26 pairs of opposite triangles.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that every vertex has between three and nine neighbours, and that
  three vertices which are joined to each other by edges are the corners of one of the triangles or
  the neighbours of a vertex with three neighbours. The neighbours of a vertex with three neighbours
  have at least five neighbours themselves, and only 18 combinations of their numbers are possible.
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
  depend only on the numbers of neighbours elsewhere. The proof uses 1,479 such inequalities.
* **The search.** By Euler's formula, the numbers of lines with three, four, …, nine neighbours
  satisfy one linear equation. It has 1,113 solutions, and 12 inequalities, with weights that depend
  only on the numbers of neighbours, exclude 975 of them. Prices for the neighbourhoods of the
  vertices exclude 28 others. For the 110 remaining solutions searches build the
  triangulations of the projective plane triangle by triangle, beginning with the triangles around one
  vertex. In 60 of them the least number of neighbours is four, and one search treats them together. The other 50 have
  a search each. A partial triangulation is not continued in the following cases: the solution, or all solutions of
  the common search, have fewer vertices with these numbers of neighbours; the lengths exceed the budget; the
  partial triangulation contains one of the excluded neighbourhoods, or, in the searches for one solution, one of the
  small maps. Lean does not
  trust the program that found the steps of the search: the kernel repeats all of them. They
  are stored in 12.3 million numbers of 64 bits. The
  result is a list of 2,517 triangulations.
* **The other triangulations.** For 2,420 of the 2,516 triangulations that do not belong to $X$ a single
  inequality, with weights made for the triangulation, shows that no configuration has it. For the
  other 96 the possible lengths of the edges are divided into parts, with one inequality for each
  part, 44,891 in all. The largest of these divisions has 17,913 parts.
* **The triangulation of $X$.** The hull of $X$ can be deformed in one direction with only a small change of the
  least angle. So the inequalities alone do not lead to a small neighbourhood of $X$, and this is the largest part of
  the proof. Let $Y$ have the triangulation of $X$. This triangulation has four symmetries (with the
  identity), and the labels of $Y$ are chosen so that a certain edge is the longest of its images under them. The possible lengths of the edges are
  divided into parts. In 95,300 parts an inequality shows that there is no $Y$, and in 3,965 parts the choice of
  the labels excludes it. The other parts are contained in 291 regions. The angles at the vertices add up to
  $2\pi$, and repeated use of these equations shows that 288 of the regions contain no $Y$ at all, and that in the
  other three the inner products of $Y$ at the edges differ from those of $X$ by at most $61/40000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Fourteen combinations
  of these equations are linear relations between the 39 differences of the inner products at the
  edges. For each of the 26 pairs of lines at the least angle, take two points of these lines that are
  joined by an edge. Their inner product is $\cos\theta(X)$ in $X$, and in $Y$ it is not larger. With this
  the relations force all differences to be zero. So $X$ and $Y$ have the same lengths of the edges,
  and $Y$ is congruent to $X$.
* **No 15 lines.** That there are no 15 lines with angles of at least $\arccos c_0$ has a proof of
  the same form. The greatest possible least angle of 15 lines is smaller by about half a degree, and
  so this proof is much shorter: a search leaves six triangulations of the projective plane with 15
  vertices, and seven inequalities exclude them. It uses that there are no 16 lines with a
  slightly smaller angle, which one inequality shows. The theorems about 15 or 16 lines are not used.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the proof in mathematical language.

## Lean entry points

- [Showcase14.lean](Showcase14.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase14_WithProofs.lean](Showcase14_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/L14/Statement.lean](LeanCode/L14/Statement.lean): the theorem in the form of the library,
  `L14.Lines14`, with inner products in place of angles.
  [Lines/LeastAngle.lean](../LeanCode/Lines/LeastAngle.lean) translates it into the statement of the
  showcase file.
- [LeanCode/L14/Proof.lean](LeanCode/L14/Proof.lean): the end of the proof, `L14.lines14`.
- [LeanCode/L14/Ref.lean](LeanCode/L14/Ref.lean): the best configuration exists, `L14.exists_X`.
- [Lines/GeoAnti.lean](../LeanCode/Lines/GeoAnti.lean): the convex hull as a triangulation that is
  invariant under the antipodal map, `Lines.exists_hullA`.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Metric.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound the
  functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [Shared/L14/More.lean](../LeanCode/Shared/L14/More.lean): every vertex has between three and nine neighbours
  (`L14.degrees`), closed paths of three edges (`L14.clique3`), and the neighbours of a vertex with
  three neighbours (`L14.tip`). [Shared/L14/Fours.lean](../LeanCode/Shared/L14/Fours.lean): the vertices with
  four neighbours, `L14.Fours.neighbours`.
- [Shared/L14/Budget.lean](../LeanCode/Shared/L14/Budget.lean), [Shared/L14/SparseL.lean](../LeanCode/Shared/L14/SparseL.lean)
  and [Lines/GenLen.lean](../LeanCode/Lines/GenLen.lean): the budget for the lengths, `Rows.Budget14.budget`,
  and the parts of a triangulation that exceed it, `L14.Gen.exits_sound`.
- [LeanCode/L14/Classes.lean](LeanCode/L14/Classes.lean): the solutions of Euler's equation,
  `L14.classes`.
- [Lines/ForbidOk.lean](../LeanCode/Lines/ForbidOk.lean): an accepted inequality excludes a small map
  (`Lines.Forbid.rowOK_sound`). [LeanCode/L14/Forbid.lean](LeanCode/L14/Forbid.lean): the same for 14 lines,
  `L14.Fb.part`.
- [Lines/GenStep.lean](../LeanCode/Lines/GenStep.lean): the steps of the search are sound (`Lines.Gen.runs_ok`).
  Its ends: [Lines/SrchFit.lean](../LeanCode/Lines/SrchFit.lean) (no solution of the common search,
  `Lines.Gen.ex_fit`), [Lines/GenLen.lean](../LeanCode/Lines/GenLen.lean) (the budget) and
  [Lines/SrchForbid.lean](../LeanCode/Lines/SrchForbid.lean) (a small map, `Lines.Gen.ex_forbid`).
- [LeanCode/L14/SrF.lean](LeanCode/L14/SrF.lean) and [LeanCode/L14/SrA.lean](LeanCode/L14/SrA.lean): the common
  search and the searches for single solutions.
  [LeanCode/L14/Gen.lean](LeanCode/L14/Gen.lean): the result for 14 lines, `L14.Gen.search`.
- [Lines/CertPair.lean](../LeanCode/Lines/CertPair.lean): a triangulation is excluded by one
  inequality (`Lines.Pair.one_sound`).
  [Lines/CertPairTree.lean](../LeanCode/Lines/CertPairTree.lean): the division of the possible lengths
  into parts (`Lines.Pair.into_of_run`).
- [LeanCode/L14/COut.lean](LeanCode/L14/COut.lean): the other triangulations are excluded
  (`L14.COut.out`).
- [Lines/CertSym.lean](../LeanCode/Lines/CertSym.lean): the choice of the labels by the symmetries of a triangulation
  (`Rows.Symmetry.finish`). [LeanCode/L14/CBestCover.lean](LeanCode/L14/CBestCover.lean): the triangulation of $X$ leads
  to the regions, `L14.CBestCover.cover`.
- [Lines/CertRegionAbs.lean](../LeanCode/Lines/CertRegionAbs.lean): a region contains no configuration
  (`Lines.LocK.none_cell`). [LeanCode/L14/RegionA.lean](LeanCode/L14/RegionA.lean),
  [RegionB.lean](LeanCode/L14/RegionB.lean) and [RegionD.lean](LeanCode/L14/RegionD.lean): the regions around $X$ shrink
  (`L14.IsX.regionA`, …). [LeanCode/L14/CEnd.lean](LeanCode/L14/CEnd.lean): the end of the triangulation of $X$,
  `L14.CEnd.fin`.
- [LeanCode/L14/Loc.lean](LeanCode/L14/Loc.lean): uniqueness in the last neighbourhood,
  `L14.IsX.local_unique`, from the general theorem `Lines.LocK.unique_lines` in
  [Lines/Loc.lean](../LeanCode/Lines/Loc.lean).
- [Shared/L14/None15.lean](../LeanCode/Shared/L14/None15.lean): there are no 15 lines with angles of at least
  $\arccos c_0$, `L14.no15`.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions in
  the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase14.lean](Showcase14.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase14_WithProofs.lean](Showcase14_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The readable Lean modules of the case: the statement, the parts of the proof for 14 lines, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 955 further Lean modules in 8 compressed archives; `unpack.py` writes them into `LeanCode`. |
| [Visualization](Visualization) | The animation above, an SVG file, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 14
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase14 Showcase14_WithProofs
```

unpack the data modules of this case and of the common library, and compile the two showcase files
with everything that they import. `Showcase14.lean` produces one expected `sorry` warning. The other
warnings concern a deprecated tactic name, large exponents and an unused name. `unpack.py` compares
all modules with the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is
the number of modules that are compiled at a time. With the option `--log-level=warning` Lake shows
warnings and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name
a file of the compiler: they come from the part of Lean that translates definitions into executable
code, which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks
the numbers themselves, and the build ends without an error.

The proof consists of 1292 modules on top of Mathlib. The build took 20 hours of CPU time,
and no process needed more than 8.6 GB of memory (the compiled files that it maps into its memory are
included). The compiled files take 4.1 GB of disk space. The program `leanchecker` of Lean has sent
the compiled modules through the kernel once more and accepted all of them; the times of the single modules
add up to 20 hours. These figures were measured on a server that ran other jobs.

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
the projective plane. Here the search in the kernel takes the place of this list. A small search with the same
checkers shows that there are no 15 lines at the angle $\arccos c_0$. The separate search for the
largest term of every triangle is replaced by tables that are common to all triangles. All weights are new.
