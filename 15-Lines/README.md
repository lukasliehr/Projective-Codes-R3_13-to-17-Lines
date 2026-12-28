# The optimal packing of 15 lines

> This folder belongs to a [repository](../README.md) with optimal packings of lines in three-dimensional space, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**. The project homepage is [lean-geometry.com](https://lean-geometry.com).

This folder contains a Lean 4 formalization of the following theorem. Among all sets of 15 lines
through the origin of $\mathbb{R}^3$ there is one with the greatest possible least angle, and it is
unique up to orthogonal transformations. The 15 lines meet the unit sphere in the vertices of three
regular pentagons, which lie on circles of latitude, and in the opposite points. The least angle is

```math
\arccos 0.786558571135581307\ldots=38.1349423120\ldots^\circ .
```

The theorem has a second form. Around each of the 30 points in which the lines meet the unit sphere
draw the spherical cap whose angular radius is half the least angle. These 30 caps have the same
size, and no two of them overlap. So the theorem also determines the largest size of 30 equal caps
that do not overlap and that come in 15 pairs with opposite centres.

![The best packing of 15 lines, rotating: 30 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/15-lines.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{14})$ of 15 unit vectors of $\mathbb{R}^3$. The
vector $y_i$ gives a line through the origin, and $-y_i$ gives the same line. The angle between the
lines of two unit vectors $x$ and $y$ is

```math
\angle(x,y)=\arccos\,|\langle x,y\rangle|\in[0,\pi/2].
```

The *least angle* of the configuration $Y$ is

```math
\theta(Y)=\min_{0\le i\lt j\le 14}\angle(y_i,y_j).
```

The configuration $Y$ is *congruent* to a configuration $Z$ if there are an orthogonal map
$U:\mathbb{R}^3\to\mathbb{R}^3$, a permutation $\sigma$ of the labels $0,\ldots,14$ and signs
$\varepsilon_i\in\lbrace1,-1\rbrace$ with

```math
y_i=\varepsilon_i\,U z_{\sigma(i)}\qquad(i=0,\ldots,14).
```

This means that $U$ maps the 15 lines of $Z$ to the 15 lines of $Y$.

For a real number $c$ near $0.7866$ let

```math
\begin{aligned}
\alpha(c)&=\arccos\sqrt{\frac{1-c}{1-\cos(2\pi/5)}},\\
\beta(c)&=\frac12\left(\arccos c+\arccos\left(\frac{3-\cos(\pi/5)}{1+\cos(\pi/5)}\,c\right)\right),\\
\gamma(c)&=\frac12\left(\arccos c-\arccos\left(\frac{3-\cos(\pi/5)}{1+\cos(\pi/5)}\,c\right)\right).
\end{aligned}
```

Let $p(\lambda,\mu)=(\cos\lambda\cos\mu,\cos\lambda\sin\mu,\sin\lambda)$ be the point of the unit
sphere with the latitude $\lambda$ and the longitude $\mu$. The configuration
$X(c)=(x_0,\ldots,x_{14})$ consists of the vectors

```math
x_i=\begin{cases}
p\big(\alpha(c),\tfrac{2\pi i}5\big)&(0\le i\le4),\\[2pt]
p\big(\beta(c),\tfrac{\pi(2i+1)}5\big)&(5\le i\le9),\\[2pt]
p\big(\gamma(c),\tfrac{2\pi i}5\big)&(10\le i\le14).
\end{cases}
```

So the $x_i$ are the vertices of three regular pentagons on circles of latitude, and the second
pentagon is turned by $36^\circ$ against the two others. For all $c$ near $0.7866$ the following inner
products of these vectors are $c$ or $-c$: those of neighbouring vertices of the first pentagon, and
those of a vertex of the second and a vertex of the third pentagon whose longitudes differ by
$36^\circ$ or by $180^\circ$. The number $c$ of the theorem is given by one more condition: the inner
product of a vertex of the first and a vertex of the second pentagon whose longitudes differ by
$36^\circ$ is also $c$, that is,

```math
\cos\frac{\pi}{5}\,\cos\alpha(c)\cos\beta(c)+\sin\alpha(c)\sin\beta(c)=c .\tag{1}
```

For this number the latitudes $\alpha(c)$, $\beta(c)$ and $\gamma(c)$ are about $56.2353^\circ$,
$27.9198^\circ$ and $10.2152^\circ$.

Let $K$ be the set of the following 30 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,1),\ (0,4),\ (0,5),\ (0,9),\ (1,2),\ (1,5),\ (1,6),\ (2,3),\ (2,6),\ (2,7),\\
(3,4),\ (3,7),\ (3,8),\ (4,8),\ (4,9),\ (5,10),\ (5,11),\ (5,13),\ (6,11),\ (6,12),\\
(6,14),\ (7,10),\ (7,12),\ (7,13),\ (8,11),\ (8,13),\ (8,14),\ (9,10),\ (9,12),\ (9,14).
\end{gathered}
```

## Formalized theorem

**Theorem.** There is a real number $c$ with $0.786558571135581307\lt c\lt0.786558571135581308$
that satisfies equation (1), such that the configuration $X=X(c)$ has the following properties:

1. Every configuration $Y$ of 15 lines satisfies $\theta(Y)\le\theta(X)$, with equality if and only
   if $Y$ is congruent to $X$.
2. The least angle of $X$ is $\theta(X)=\arccos c$.
3. In degrees, $38.1349423120^\circ\lt\theta(X)\lt38.1349423121^\circ$.
4. For $0\le i\lt j\le14$ the lines of $x_i$ and $x_j$ have the angle $\theta(X)$ if and only if
   $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. The
first two properties also determine the number $c$: it is the cosine of the greatest least angle.

`optimal_15_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase15.lean](Showcase15.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `IsRoot c` says that $c$ lies between the two bounds and satisfies
equation (1), `X c` is the configuration $X(c)$, `contacts` is the list of the 30 pairs of $K$,
`leastAngle (X c)` is $\theta(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem optimal_15_lines :
    ∃ c : ℝ, IsRoot c ∧
      IsUniqueMaximizer (X c) ∧
      leastAngle (X c) = arccos c ∧
      38.1349423120 < inDegrees (leastAngle (X c)) ∧ inDegrees (leastAngle (X c)) < 38.1349423121 ∧
      ∀ i j, i < j → (IsContact (X c) i j ↔ (i, j) ∈ contacts)
```

The definitions of the terms in it are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 15 → Point` has the members `Y 0`, …, `Y 14`, `‖x‖` is the length
and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of real
numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 15)` that of the permutations of
the labels.

```lean
def IsConfiguration (Y : Fin 15 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def lineAngle (x y : Point) : ℝ :=
  arccos |inner ℝ x y|

def leastAngle (Y : Fin 15 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

def IsContact (Y : Fin 15 → Point) (i j : Fin 15) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

def Congruent (Y Z : Fin 15 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 15)) (ε : Fin 15 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 15 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)

def IsRoot (c : ℝ) : Prop :=
  0.786558571135581307 < c ∧ c < 0.786558571135581308 ∧
    cos (π / 5) * cos (α c) * cos (β c) + sin (α c) * sin (β c) = c

def X (c : ℝ) (i : Fin 15) : Point :=
  if i < 5 then point (α c) (2 * π * i / 5)
  else if i < 10 then point (β c) (π * (2 * i + 1) / 5)
  else point (γ c) (2 * π * i / 5)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_15_lines` in
[Showcase15_WithProofs.lean](Showcase15_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c=\cos\theta(X)=0.7865585711\ldots$ and $c_0=0.7865586$. Let $Y$ be a configuration of 15 lines
with $\theta(Y)\ge\theta(X)$. Then $|\langle y_i,y_j\rangle|\le c\lt c_0$ for $i\ne j$. The proof
shows that $Y$ is congruent to $X$.

* **The 30 points.** The points $\pm y_i$ of the unit sphere form a set of 30 points that is
  invariant under the antipodal map $\tau(x)=-x$. The inner product of two different ones is at most
  $c_0$.
* **No further line.** There are no 32 points on the sphere with pairwise inner products of at most
  $c_0$, so there are no 16 lines with angles of at least $\arccos c_0$. Hence every point of the
  sphere has an inner product of more than $c_0$ with one of the 30 points, and the convex hull of
  these points contains the origin in its interior. Its faces are cut into triangles, opposite faces
  in the same way. This gives a triangulation of the sphere that is invariant under $\tau$. Opposite
  edges have the same length. The quotient by $\tau$ is a triangulation of the projective plane with
  15 vertices, 42 edges and 28 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the hull
  is convex at every edge. Weights for the vertices and for the edges combine these conditions into
  one inequality for a sum over the triangles, in which the term of a triangle depends only on its
  three sides. If the upper bounds of the terms are too small together, then no configuration has
  this triangulation. The terms consist of a few functions of one side. Tables of integers bound
  these functions on a grid, and so the upper bound for a triangle is a finite computation. Opposite
  triangles have the same terms. So a certificate needs one weight for each of the 15 lines and one
  bound for each of the 28 pairs of opposite triangles.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 32 points as above, that every vertex has between
  four and eight neighbours, and that three vertices which are joined to each other by edges are
  always the corners of one of the triangles. It also shows that vertices with four neighbours are
  not close to each other: a vertex with four, five or six neighbours is joined to at most one, two or
  three vertices with four neighbours, respectively.
* **Paths to the antipode.** A path of edges from a point $x$ to $-x$ has at least the length $\pi$.
  So such a path has at least three edges. For many of the possible lists of the numbers of
  neighbours the inequality shows that it even has at least four. For these lists every closed path of
  edges in the triangulation of the projective plane that cannot be contracted to a point has at least
  four edges.
* **The search.** By Euler's formula, the numbers of lines with four, five, six, seven and eight
  neighbours satisfy one linear equation. It has 128 solutions. Two inequalities, with weights that
  depend only on the numbers of neighbours, exclude 86 of them. Prices for the neighbourhoods of the
  vertices, which depend on the numbers of neighbours of the vertices in them, exclude seven others.
  For each of the 35 remaining solutions a search builds the triangulations of the projective plane
  triangle by triangle, and a partial triangulation whose prices exceed a budget is not continued.
  Lean does not trust the program that found the steps of the search: the kernel repeats all of
  them. They are stored in 8.1 million numbers of 64 bits, which are compressed to 17.3 MB of
  text. The result is a list of 3,604 triangulations, one of which is that of $X$.
* **The other triangulations.** For 3,584 of the 3,603 other triangulations a single inequality, with
  weights made for the triangulation, shows that no configuration has it. For the other 19 the
  possible lengths of the edges are divided into parts, with one inequality for each part. The
  largest of these divisions has 3,505 parts.
* **The triangulation of $X$.** In the same way, 2,515 inequalities show: if $Y$ has the
  triangulation of $X$, then after a relabelling the inner products of $Y$ at the edges differ from
  those of $X$ by at most $11/400$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Thirteen
  combinations of these equations are linear relations between the 42 differences of the inner
  products at the edges. For each of the 30 pairs of lines at the least angle, take two points of
  these lines that are joined by an edge. Their inner product is $c$ in $X$, and in $Y$ it is not
  larger. With this the relations force all differences to be zero. So $X$ and $Y$ have the same
  lengths of the edges, and $Y$ is congruent to $X$.

The symmetry of $X$ under rotations by $72^\circ$ is not assumed. It is a consequence of the theorem.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the proof in mathematical language.

## Lean entry points

- [Showcase15.lean](Showcase15.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase15_WithProofs.lean](Showcase15_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/L15/Statement.lean](LeanCode/L15/Statement.lean): the theorem in the form of the library,
  `L15.Lines15`, with inner products in place of angles.
  [Lines/LeastAngle.lean](../LeanCode/Lines/LeastAngle.lean) translates it into the statement of the
  showcase file.
- [LeanCode/L15/Proof.lean](LeanCode/L15/Proof.lean): the end of the proof, `L15.lines15`.
- [LeanCode/L15/Exact.lean](LeanCode/L15/Exact.lean): the equation for $c$ has a solution
  (`L15.exists_root`), and the inner products of the vectors of $X$ (`L15.inner_eq`).
  [LeanCode/L15/IsX.lean](LeanCode/L15/IsX.lean): the lines at the least angle and the decimals of the
  coordinates, `L15.Root.isX`.
- [Lines/GeoAnti.lean](../LeanCode/Lines/GeoAnti.lean): the convex hull as a triangulation that is
  invariant under the antipodal map, `Lines.exists_hullA`.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Metric.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound the
  functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [Shared/L15/More.lean](../LeanCode/Shared/L15/More.lean): no 16 lines (`L15.none16`), every vertex has
  between four and eight neighbours (`L15.degrees`), and three vertices that are joined to each other
  are the corners of a triangle (`L15.clique`). [Shared/L15/Fours.lean](../LeanCode/Shared/L15/Fours.lean): the
  vertices with four neighbours, `L15.Fours.neighbours`.
- [LeanCode/L15/P3.lean](LeanCode/L15/P3.lean): the condition for "no path of three edges from a point
  to its antipode", `L15.P3.no_path3`.
- [Lines/Price.lean](../LeanCode/Lines/Price.lean): the prices of the neighbourhoods of the vertices.
  [LeanCode/L15/Classes.lean](LeanCode/L15/Classes.lean): the 128 solutions of Euler's equation,
  `L15.classes`.
- [Lines/GenStep.lean](../LeanCode/Lines/GenStep.lean) and
  [Lines/GenEnd.lean](../LeanCode/Lines/GenEnd.lean): the search is sound.
  [LeanCode/L15/Gen.lean](LeanCode/L15/Gen.lean): its result for 15 lines, `L15.Gen.search`.
- [Lines/CertPair.lean](../LeanCode/Lines/CertPair.lean): a triangulation is excluded by one
  inequality (`Lines.Pair.one_sound`).
  [Lines/CertPairTree.lean](../LeanCode/Lines/CertPairTree.lean): the division of the possible lengths
  into parts (`Lines.Pair.into_of_run`).
- [LeanCode/L15/COut.lean](LeanCode/L15/COut.lean): the other triangulations are excluded
  (`L15.COut.out`). [LeanCode/L15/CEnd.lean](LeanCode/L15/CEnd.lean): the triangulation of $X$ leads
  to the neighbourhood of $X$ (`L15.CEnd.near`).
- [LeanCode/L15/Loc.lean](LeanCode/L15/Loc.lean): uniqueness in this neighbourhood,
  `L15.IsX.local_unique`, from the general theorem `Lines.LocK.unique_lines` in
  [Lines/Loc.lean](../LeanCode/Lines/Loc.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions in
  the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase15.lean](Showcase15.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase15_WithProofs.lean](Showcase15_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 16 readable Lean modules of the case: the statement, the parts of the proof for 15 lines, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 377 further Lean modules in 6 compressed archives. `unpack.py` writes them into `LeanCode/L15`. |
| [Visualization](Visualization) | The animation above, an SVG file, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 15
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase15 Showcase15_WithProofs
```

unpack the data modules of this case, and compile the two showcase files with everything that they
import. `Showcase15.lean` produces one expected `sorry` warning. The other warnings concern a
deprecated tactic name, large exponents and an unused name. `unpack.py` compares all modules with
the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number of
modules that are compiled at a time. With the option `--log-level=warning` Lake shows warnings and
errors only. Without it Lake also prints many lines that begin with `PANIC at` and name a file of
the compiler: they come from the part of Lean that translates definitions into executable code,
which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks the
numbers themselves, and the build ends without an error.

The proof consists of 567 modules on top of Mathlib. The build took 4.2 hours of CPU time,
and no process needed more than 8.8 GB of memory (the compiled files that it maps into its memory are
included). The compiled files take 1.2 GB of disk space. The program `leanchecker` of Lean has sent
the compiled modules through the kernel once more and accepted all of them; the times of the single modules
add up to 4.1 hours. These figures were measured on a server that ran other jobs.

## The reference proof

The configuration was found numerically by Conway, Hardin and Sloane in their
[study of packings in Grassmannian spaces](https://arxiv.org/abs/math/0208004) (1996). An earlier
computer-assisted proof of the theorem, with programs that verify its own certificates, preceded the
formalization. The plan of the Lean proof is taken from there: the triangulation that is
invariant under the antipodal map, the inequality for a triangulation, with weights that take the
convexity at the edges into account, the reduction to finitely many triangulations of the projective
plane, and the comparison near the configuration $X$.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. There, a program for the generation of graphs lists about 100 million triangulations of
the projective plane, and those with 68 possible lists of the numbers of neighbours are kept. Here
the search in the kernel takes the place of this list. The separate search for the largest term of
every triangle is replaced by tables that are common to all triangles. All weights are new.
