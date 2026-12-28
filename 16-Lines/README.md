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

The theorem has a second form. The 16 lines meet the unit sphere in 32 points, the 12 vertices of
the icosahedron and the 20 centres of its faces, projected to the sphere. Around each of these
points draw the spherical cap whose angular radius is half the least angle. These 32 caps have the
same size, and no two of them overlap. So the theorem also determines the largest size of 32 equal
caps that do not overlap and that come in 16 pairs with opposite centres. In the best arrangement
each cap around a vertex touches the caps of the five faces that meet there, and each cap around the
centre of a face touches the caps of its three vertices.

![The best packing of 16 lines, rotating: 32 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](Visualization/16-lines.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{15})$ of 16 unit vectors of $\mathbb{R}^3$. The
vector $y_i$ gives a line through the origin, and $-y_i$ gives the same line. The angle between the
lines of two unit vectors $x$ and $y$ is

```math
\angle(x,y)=\arccos\,|\langle x,y\rangle|\in[0,\pi/2].
```

The *least angle* of the configuration $Y$ is

```math
\theta(Y)=\min_{0\le i\lt j\le 15}\angle(y_i,y_j).
```

The configuration $Y$ is *congruent* to a configuration $Z$ if there are an orthogonal map
$U:\mathbb{R}^3\to\mathbb{R}^3$, a permutation $\sigma$ of the labels $0,\ldots,15$ and signs
$\varepsilon_i\in\lbrace1,-1\rbrace$ with

```math
y_i=\varepsilon_i\,U z_{\sigma(i)}\qquad(i=0,\ldots,15).
```

This means that $U$ maps the 16 lines of $Z$ to the 16 lines of $Y$.

Let $\varphi=(1+\sqrt5)/2$ be the golden ratio, $a=1/\sqrt{1+\varphi^2}$ and $b=1/\sqrt3$. The
configuration $X=(x_0,\ldots,x_{15})$ consists of the vectors

```math
\begin{aligned}
&x_0=a(0,1,\varphi), && x_1=a(\varphi,0,1), && x_2=a(1,\varphi,0),\\
&x_3=a(0,1,-\varphi), && x_4=a(-\varphi,0,1), && x_5=a(1,-\varphi,0),\\
&x_6=b(1,1,1), && x_7=b(1,1,-1), && x_8=b(1,-1,1), && x_9=b(1,-1,-1),\\
&x_{10}=b(0,\varphi,\varphi^{-1}), && x_{11}=b(\varphi^{-1},0,\varphi), && x_{12}=b(\varphi,\varphi^{-1},0),\\
&x_{13}=b(0,\varphi,-\varphi^{-1}), && x_{14}=b(-\varphi^{-1},0,\varphi), && x_{15}=b(\varphi,-\varphi^{-1},0).
\end{aligned}
```

The first six are vertices of a regular icosahedron, one of each opposite pair, and the last ten
are its face centres, one of each opposite pair. All 16 vectors have the length 1. Let $K$ be the
set of the following 30 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,6),\ (0,9),\ (0,10),\ (0,11),\ (0,14),\ (1,6),\ (1,8),\ (1,11),\ (1,12),\ (1,15),\\
(2,6),\ (2,7),\ (2,10),\ (2,12),\ (2,13),\ (3,7),\ (3,8),\ (3,11),\ (3,13),\ (3,14),\\
(4,7),\ (4,9),\ (4,12),\ (4,14),\ (4,15),\ (5,8),\ (5,9),\ (5,10),\ (5,13),\ (5,15).
\end{gathered}
```

## Formalized theorem

**Theorem.** The configuration $X$ has the following properties:

1. Every configuration $Y$ of 16 lines satisfies $\theta(Y)\le\theta(X)$, with equality if and only
   if $Y$ is congruent to $X$.
2. The least angle of $X$ is $\theta(X)=\arccos\sqrt{(5+2\sqrt5)/15}$.
3. In degrees, $37.3773681406^\circ\lt\theta(X)\lt37.3773681407^\circ$.
4. For $0\le i\lt j\le15$ the lines of $x_i$ and $x_j$ have the angle $\theta(X)$ if and only if
   $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$.

`optimal_16_lines` is the Lean formulation of this theorem. The following declaration is from
[Showcase16.lean](Showcase16.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X` is the configuration $X$, `contacts` is the list of the 30 pairs of
$K$, `leastAngle X` is $\theta(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem optimal_16_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos √((5 + 2 * √5) / 15) ∧
    37.3773681406 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 37.3773681407 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 16 → Point` has the members `Y 0`, …, `Y 15`, `‖x‖` is the length
and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of real
numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 16)` that of the permutations of
the labels.

```lean
def IsConfiguration (Y : Fin 16 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def lineAngle (x y : Point) : ℝ :=
  Real.arccos |inner ℝ x y|

def leastAngle (Y : Fin 16 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = lineAngle (Y i) (Y j)}

def IsContact (Y : Fin 16 → Point) (i j : Fin 16) : Prop :=
  lineAngle (Y i) (Y j) = leastAngle Y

def Congruent (Y Z : Fin 16 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 16)) (ε : Fin 16 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 16 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastAngle Y ≤ leastAngle Z ∧ (leastAngle Y = leastAngle Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `optimal_16_lines` in
[Showcase16_WithProofs.lean](Showcase16_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither `native_decide`
nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c=\cos\theta(X)=0.7946544722\ldots$ and $c_0=0.7946553$. Let $Y$ be a configuration of 16 lines
with $\theta(Y)\ge\theta(X)$. Then $|\langle y_i,y_j\rangle|\le c\lt c_0$ for $i\ne j$. The proof
shows that $Y$ is congruent to $X$.

* **The 32 points.** The points $\pm y_i$ of the unit sphere form a set of 32 points that is
  invariant under the antipodal map $\tau(x)=-x$. The inner product of two different ones is at most
  $c_0$.
* **No further line.** There are no 34 points on the sphere with pairwise inner products of at most
  $c_0$, so there are no 17 lines with angles of at least $\arccos c_0$. Hence every point of the
  sphere has an inner product of more than $c_0$ with one of the 32 points, and the convex hull of
  these points contains the origin in its interior. Its faces are cut into triangles, opposite faces
  in the same way. This gives a triangulation of the sphere that is invariant under $\tau$. Opposite
  edges have the same length. The quotient by $\tau$ is a triangulation of the projective plane with
  16 vertices, 45 edges and 30 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the hull
  is convex at every edge. Weights for the vertices and for the edges combine these conditions into
  one inequality for a sum over the triangles, in which the term of a triangle depends only on its
  three sides. If the upper bounds of the terms are too small together, then no configuration has
  this triangulation. The terms consist of a few functions of one side. Tables of integers bound
  these functions on a grid, and so the upper bound for a triangle is a finite computation. Opposite
  triangles have the same terms. So a certificate needs one weight for each of the 16 lines and one
  bound for each of the 30 pairs of opposite triangles.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 34 points as above, that every vertex has between
  four and seven neighbours, and that three vertices which are joined to each other by edges are
  always the corners of one of the triangles.
* **Paths to the antipode.** A path of edges from a point $x$ to $-x$ has at least the length $\pi$.
  Together with the inequality this shows that no such path has only three edges. In the
  triangulation of the projective plane this means that every closed path of edges that cannot be
  contracted to a point has at least four edges.
* **The search.** By Euler's formula, the numbers of lines with four, five, six and seven neighbours
  satisfy one linear equation. It has 40 solutions, and 24 of them are excluded by one inequality
  each. For each of the 16 others a search builds the triangulations of the projective plane
  triangle by triangle. The neighbourhood of each vertex has a price, which depends on the numbers
  of neighbours of the vertices in it, and a partial triangulation whose prices exceed a budget is
  not continued. Lean does not trust the program that found the steps of the search: the kernel
  repeats all of them. They are stored in 1.6 million numbers of 64 bits, which are compressed to
  3.5 MB of text. The result is a list of 188 triangulations, one of which is that of $X$.
* **The other triangulations.** For 186 of the 187 other triangulations a single inequality, with
  weights made for the triangulation, shows that no configuration has it. For the last one the
  possible lengths of the edges are divided into 15 parts, with one inequality for each part.
* **The triangulation of $X$.** In the same way, 124 inequalities show: if $Y$ has the triangulation
  of $X$, then after a relabelling the inner products of $Y$ at the edges differ from those of $X$
  by at most $33/1000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Sixteen combinations
  of these equations are linear relations between the 45 differences of the inner products at the
  edges. For each of the 30 pairs of a vertex axis and a face axis at the least angle, take two
  points of these lines that are joined by an edge. Their inner product is $c$ in $X$, and in $Y$ it
  is not larger. With this the relations force all differences to be zero. So $X$ and $Y$
  have the same lengths of the edges, and $Y$ is congruent to $X$.

The last step uses the antipodal symmetry. If 32 points on the sphere need not come in opposite
pairs, their least distance can be larger than that of the points $\pm x_i$: $37.4752\ldots^\circ$
in place of $37.3773\ldots^\circ$, by the solution of the
[Tammes problem for 32 points](https://github.com/lkryvono/Tammes-32-Points).

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the proof in mathematical language.

## Lean entry points

- [Showcase16.lean](Showcase16.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase16_WithProofs.lean](Showcase16_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/L16/Statement.lean](LeanCode/L16/Statement.lean): the theorem in the form of the library,
  `L16.Lines16`, with inner products in place of angles.
  [Lines/LeastAngle.lean](../LeanCode/Lines/LeastAngle.lean) translates it into the statement of the
  showcase file.
- [LeanCode/L16/Proof.lean](LeanCode/L16/Proof.lean): the end of the proof, `L16.lines16`.
- [LeanCode/L16/Exact.lean](LeanCode/L16/Exact.lean): the inner products of the lines of $X$ and the
  30 pairs at the least angle, `L16.abs_inner` and `L16.contacts`.
- [Lines/GeoAnti.lean](../LeanCode/Lines/GeoAnti.lean): the convex hull as a triangulation that is
  invariant under the antipodal map, `Lines.exists_hullA`.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Metric.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound the
  functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/L16/More.lean](LeanCode/L16/More.lean): no 17 lines (`L16.none17`), every vertex has
  between four and seven neighbours (`L16.degrees`), and three vertices that are joined to each other
  are the corners of a triangle (`L16.clique`).
- [LeanCode/L16/Ess.lean](LeanCode/L16/Ess.lean): no path of three edges from a point to its
  antipode, `L16.no_path3`, from the general theorem `Lines.no_path3` in
  [Lines/GeoEss.lean](../LeanCode/Lines/GeoEss.lean).
- [Lines/Price.lean](../LeanCode/Lines/Price.lean): the prices of the neighbourhoods of the vertices.
  [LeanCode/L16/Classes.lean](LeanCode/L16/Classes.lean): the 40 solutions of Euler's equation,
  `L16.classes`.
- [Lines/GenStep.lean](../LeanCode/Lines/GenStep.lean) and
  [Lines/GenEnd.lean](../LeanCode/Lines/GenEnd.lean): the search is sound.
  [LeanCode/L16/Gen.lean](LeanCode/L16/Gen.lean): its result for 16 lines, `L16.Gen.search`.
- [Lines/CertPair.lean](../LeanCode/Lines/CertPair.lean): a triangulation is excluded by one
  inequality (`Lines.Pair.one_sound`).
  [Lines/CertPairTree.lean](../LeanCode/Lines/CertPairTree.lean): the division of the possible lengths
  into parts (`Lines.Pair.into_of_run`).
- [LeanCode/L16/COut.lean](LeanCode/L16/COut.lean): the other triangulations are excluded
  (`L16.COut.out`). [LeanCode/L16/CEnd.lean](LeanCode/L16/CEnd.lean): the triangulation of $X$ leads
  to the neighbourhood of $X$ (`L16.CEnd.near`).
- [LeanCode/L16/Loc.lean](LeanCode/L16/Loc.lean): uniqueness in this neighbourhood,
  `L16.local_unique`, from the general theorem `Lines.LocK.unique_lines` in
  [Lines/Loc.lean](../LeanCode/Lines/Loc.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions in
  the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase16.lean](Showcase16.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase16_WithProofs.lean](Showcase16_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 16 readable Lean modules of the case: the statement, the parts of the proof for 16 lines, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 127 further Lean modules in 5 compressed archives, for the tables of the functions of a side, the prices, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. `unpack.py` writes them into `LeanCode/L16`. |
| [Visualization](Visualization) | The animation above, an SVG file of 508 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 16
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase16 Showcase16_WithProofs
```

unpack the data modules of this case, and compile the two showcase files with everything that they
import. `Showcase16.lean` produces one expected `sorry` warning. The other warnings concern a
deprecated tactic name, large exponents and an unused name. `unpack.py` compares all modules with
the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number of
modules that are compiled at a time. With the option `--log-level=warning` Lake shows warnings and
errors only. Without it Lake also prints many lines that begin with `PANIC at` and name a file of
the compiler: they come from the part of Lean that translates definitions into executable code,
which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks the
numbers themselves, and the build ends without an error.

The proof consists of 285 modules on top of Mathlib. The build took 68 minutes of CPU time,
and no process needed more than 7.6 GB of memory (the compiled files that it maps into its memory are
included). The compiled files take 0.7 GB of disk space. The program `leanchecker` of Lean has sent
the compiled modules through the kernel once more and accepted all of them; the times of the single modules
add up to 77 minutes. These figures were measured on a server that ran other jobs.

## The reference proof

The configuration was found numerically by Conway, Hardin and Sloane in their
[study of packings in Grassmannian spaces](https://arxiv.org/abs/math/0208004) (1996). An earlier
computer-assisted proof of the theorem, with programs that verify its own certificates, preceded the
formalization. The plan of the Lean proof is taken from there: the triangulation that is
invariant under the antipodal map, the inequality for a triangulation, with weights that take the
convexity at the edges into account, the reduction to finitely many triangulations of the projective
plane, and the comparison near the configuration $X$.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. Its list of 23,222 triangulations, which comes from a program for the generation of
graphs, is replaced by the search in the kernel. The separate search for the largest term of every
triangle is replaced by tables that are common to all triangles. At the end, the reference proof
restricts the lengths of the edges by eleven steps, which use the symmetries of the icosahedron, and
then applies a theorem on the rigidity of this triangulation. Here a certificate with 124 inequalities
and one comparison of the angle sums take their place. New is also the use of paths of three edges to
the antipode before the search. All weights are new.
