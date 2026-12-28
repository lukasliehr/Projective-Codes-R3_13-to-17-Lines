# Optimal packings of 13 to 17 lines in three-dimensional space

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains Lean 4 formalizations of the solution of the following problem for 13, 14,
15, 16 and 17 lines: how should $n$ lines through the origin of $\mathbb{R}^3$ be placed so that
the least angle between two of them is as large as possible? For each of the five numbers the main
theorem says that a best set of $n$ lines exists, that it is unique up to orthogonal
transformations, how large its least angle is, where its lines lie, and which pairs of them have
the least angle. A set of lines through the origin is a set of points of the real projective plane,
and one with a large least angle is also called a *projective code*.

The problem has a second form. Around each of the $2n$ points in which the lines meet the unit
sphere draw the spherical cap whose angular radius is half the least angle. These caps have the
same size, and no two of them overlap. So the problem also asks how large $2n$ equal caps can be
that do not overlap and that come in $n$ pairs with opposite centres.

[![The best packing of 13 lines, rotating: 26 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](13-Lines/Visualization/13-lines.svg)](13-Lines)

[![The best packing of 14 lines, rotating: 28 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](14-Lines/Visualization/14-lines.svg)](14-Lines)

[![The best packing of 15 lines, rotating: 30 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](15-Lines/Visualization/15-lines.svg)](15-Lines)

[![The best packing of 16 lines, rotating: 32 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](16-Lines/Visualization/16-lines.svg)](16-Lines)

[![The best packing of 17 lines, rotating: 34 equal caps around the points where the lines meet the unit sphere, and arcs that join the centres of caps that touch.](17-Lines/Visualization/17-lines.svg)](17-Lines)

The figures show the best packings of 13, 14, 15, 16 and 17 lines: the caps, and arcs between the
centres of caps that touch each other. Every case has its own folder; its figure and the number in
the first column of the following table lead to it. The table lists what is proved. In the last
column sets of lines that differ only by an orthogonal transformation count as one.

| Number of lines | Greatest least angle | Cosine of this angle | Pairs of lines at this angle | Best sets of lines |
| ---: | ---: | ---: | ---: | --- |
| [13](13-Lines) | 39.8130797507…° | 0.7681373763…, a root of $x^5+13x^4+42x^3+42x^2-75x+9$ | 25 | one, with coordinates that are given by this root |
| [14](14-Lines) | 38.6824218627…° | 0.7806221927… | 26 | one, with coordinates that are given up to $10^{-11}$ |
| [15](15-Lines) | 38.1349423120…° | 0.7865585711… | 30 | one: the lines through the vertices of three regular pentagons, which lie on circles of latitude |
| [16](16-Lines) | 37.3773681406…° | $\sqrt{(5+2\sqrt5)/15}$ = 0.7946544722… | 30 | one: the six axes through opposite vertices and the ten axes through opposite faces of a regular icosahedron |
| [17](17-Lines) | 35.2352971930…° | 0.8167896308… | 32 | one, with coordinates that are given up to $10^{-11}$ |

For at most 12 lines the best packings are known, with a formalization in Lean (see
[Background](#background)).

## Preliminaries

A line through the origin is given by a unit vector $x$, and $-x$ gives the same line. A
*configuration* of $n$ lines is a family $Y=(y_0,\ldots,y_{n-1})$ of unit vectors of
$\mathbb{R}^3$. The angle between the lines of $x$ and $y$ is
$\angle(x,y)=\arccos|\langle x,y\rangle|\in[0,\pi/2]$, and the *least angle* of $Y$ is

```math
\theta(Y)=\min_{0\le i\lt j\le n-1}\angle(y_i,y_j).
```

Two configurations $Y$ and $Z$ are *congruent* if the lines of $Y$ arise from those of $Z$ by an
orthogonal transformation of $\mathbb{R}^3$ and a relabelling, that is, if there are an orthogonal
map $U$, a permutation $\sigma$ of the labels and signs $\varepsilon_i\in\lbrace1,-1\rbrace$ with
$y_i=\varepsilon_i\,U z_{\sigma(i)}$ for all $i$.

## Formalized theorems

**Theorem.** Let $n\in\lbrace13,14,15,16,17\rbrace$. There is a configuration $X$ of $n$ lines with
$\theta(Y)\le\theta(X)$ for all configurations $Y$ of $n$ lines, and $\theta(Y)=\theta(X)$ holds if
and only if $Y$ is congruent to $X$. The angle $\theta(X)$ and the number of pairs of lines of $X$
at this angle are those of the table above.

The five theorems `optimal_13_lines`, `optimal_14_lines`, `optimal_15_lines`, `optimal_16_lines` and
`optimal_17_lines` are the Lean formulations, one for each number of lines. Each of them is stated
in a file `Showcase<n>.lean`, which contains all definitions that the statement uses and imports
only Mathlib. The definitions of the angles and of congruent configurations are the same in the
five files, up to the number of lines. The following ones are from
[Showcase13.lean](13-Lines/Showcase13.lean).

```lean
abbrev Point := EuclideanSpace ℝ (Fin 3)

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

def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi
```

Here `Point` is the Euclidean space $\mathbb{R}^3$, a family `Y : Fin 13 → Point` has the members
`Y 0`, …, `Y 12`, `‖x‖` is the length and `inner ℝ x y` the inner product. `sInf S` is the greatest
lower bound of a set `S` of real numbers, here the smallest element of a finite set.
`Point ≃ₗᵢ[ℝ] Point` is the type of the orthogonal transformations of $\mathbb{R}^3$, and
`Equiv.Perm (Fin 13)` that of the permutations of the labels. `IsContact Y i j` says that the lines
`i` and `j` have the least angle, and `inDegrees` converts an angle from radians into degrees.

In the statements below `contacts` is the list of the pairs of lines at the least angle, which the
file gives in full, `!₂[x, y, z]` is the vector with the coordinates $(x,y,z)$, and `![x₀, …]` is
the family with these entries. The README of each case states its theorem in mathematical language,
with the coordinates of the best configuration and the list of the pairs.

### 13 lines

The cosine $c$ of the greatest least angle is the root of the polynomial of the table between
$0.71$ and $1$. The coordinates of the best configuration `X c` are polynomials in $c$ with integer
coefficients, which the functions `x`, `y` and `z` contain, multiplied by the two square roots
`u c` and `v c`.

```lean
def IsRoot (c : ℝ) : Prop :=
  0.71 < c ∧ c < 1 ∧ c ^ 5 + 13 * c ^ 4 + 42 * c ^ 3 + 42 * c ^ 2 - 75 * c + 9 = 0

def X (c : ℝ) (i : Fin 13) : Point :=
  !₂[x c i / 72, u c * y c i / 144, v c * z c i / 48]

theorem optimal_13_lines :
    ∃ c : ℝ, IsRoot c ∧
      IsUniqueMaximizer (X c) ∧
      leastAngle (X c) = Real.arccos c ∧
      0.768137376314584 < c ∧ c < 0.768137376314585 ∧
      39.8130797507 < inDegrees (leastAngle (X c)) ∧ inDegrees (leastAngle (X c)) < 39.8130797508 ∧
      ∀ i j, i < j → (IsContact (X c) i j ↔ (i, j) ∈ contacts)
```

### 14 lines

The best configuration is a solution of a system of polynomial equations, and the theorem gives it
by decimals: `X₀` is a table of 14 vectors with twelve decimal places, and every coordinate of the
best configuration agrees with the table up to $10^{-11}$.

```lean
theorem optimal_14_lines :
    ∃ X : Fin 14 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      38.6824218627 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 38.6824218628 ∧
      0.780622192785236 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.780622192785237 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

### 15 lines

The unit vectors of the best configuration are the vertices of three regular pentagons on the
circles of latitude `α c`, `β c` and `γ c`, and the second pentagon is turned by $36^\circ$ against
the two others. The number $c$ is given by the condition `IsRoot c`, which says that one more inner
product is equal to $c$. In this file `arccos`, `cos` and `sin` are the functions of a real number,
and `π` is the number $\pi$.

```lean
def point (latitude longitude : ℝ) : Point :=
  !₂[cos latitude * cos longitude, cos latitude * sin longitude, sin latitude]

def α (c : ℝ) : ℝ := arccos √((1 - c) / (1 - cos (2 * π / 5)))

def β (c : ℝ) : ℝ := (arccos c + arccos ((3 - cos (π / 5)) / (1 + cos (π / 5)) * c)) / 2

def γ (c : ℝ) : ℝ := (arccos c - arccos ((3 - cos (π / 5)) / (1 + cos (π / 5)) * c)) / 2

def IsRoot (c : ℝ) : Prop :=
  0.786558571135581307 < c ∧ c < 0.786558571135581308 ∧
    cos (π / 5) * cos (α c) * cos (β c) + sin (α c) * sin (β c) = c

def X (c : ℝ) (i : Fin 15) : Point :=
  if i < 5 then point (α c) (2 * π * i / 5)
  else if i < 10 then point (β c) (π * (2 * i + 1) / 5)
  else point (γ c) (2 * π * i / 5)

theorem optimal_15_lines :
    ∃ c : ℝ, IsRoot c ∧
      IsUniqueMaximizer (X c) ∧
      leastAngle (X c) = arccos c ∧
      38.1349423120 < inDegrees (leastAngle (X c)) ∧ inDegrees (leastAngle (X c)) < 38.1349423121 ∧
      ∀ i j, i < j → (IsContact (X c) i j ↔ (i, j) ∈ contacts)
```

### 16 lines

The best configuration consists of the six axes through opposite vertices and the ten axes through
the centres of opposite faces of a regular icosahedron. Here `φ` is the golden ratio.

```lean
def φ : ℝ := (1 + √5) / 2

def a : ℝ := 1 / √(1 + φ ^ 2)

def b : ℝ := 1 / √3

def X : Fin 16 → Point :=
  ![a • !₂[0, 1, φ],
    a • !₂[φ, 0, 1],
    a • !₂[1, φ, 0],
    a • !₂[0, 1, -φ],
    a • !₂[-φ, 0, 1],
    a • !₂[1, -φ, 0],
    b • !₂[1, 1, 1],
    b • !₂[1, 1, -1],
    b • !₂[1, -1, 1],
    b • !₂[1, -1, -1],
    b • !₂[0, φ, φ⁻¹],
    b • !₂[φ⁻¹, 0, φ],
    b • !₂[φ, φ⁻¹, 0],
    b • !₂[0, φ, -φ⁻¹],
    b • !₂[-φ⁻¹, 0, φ],
    b • !₂[φ, -φ⁻¹, 0]]

theorem optimal_16_lines :
    IsUniqueMaximizer X ∧
    leastAngle X = Real.arccos √((5 + 2 * √5) / 15) ∧
    37.3773681406 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 37.3773681407 ∧
    ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

### 17 lines

As for 14 lines, the theorem gives the best configuration by decimals: `X₀` is a table of 17
vectors with twelve decimal places.

```lean
theorem optimal_17_lines :
    ∃ X : Fin 17 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      35.2352971930 < inDegrees (leastAngle X) ∧ inDegrees (leastAngle X) < 35.2352971931 ∧
      0.816789630879238 ≤ Real.cos (leastAngle X) ∧ Real.cos (leastAngle X) ≤ 0.816789630879239 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

<table><tr><td>

**Dependencies:** The proofs of the theorems `optimal_13_lines`, `optimal_14_lines`,
`optimal_15_lines`, `optimal_16_lines` and `optimal_17_lines` in the files
[Showcase13_WithProofs.lean](13-Lines/Showcase13_WithProofs.lean),
[Showcase14_WithProofs.lean](14-Lines/Showcase14_WithProofs.lean),
[Showcase15_WithProofs.lean](15-Lines/Showcase15_WithProofs.lean),
[Showcase16_WithProofs.lean](16-Lines/Showcase16_WithProofs.lean) and
[Showcase17_WithProofs.lean](17-Lines/Showcase17_WithProofs.lean) compile and depend only on
`propext`, `Classical.choice` and `Quot.sound`, Lean's three standard axioms. They use neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $X$ be the configuration of the theorem, and let $Y$ be a configuration of $n$ lines with
$\theta(Y)\ge\theta(X)$. The $2n$ points $\pm y_i$ of the unit sphere form a set that is invariant
under the antipodal map $x\mapsto-x$. Their convex hull, with its faces cut into triangles in the
same way at opposite places, is a triangulation of the sphere that is invariant under the antipodal
map. So it is described by a triangulation of the projective plane with only $n$ vertices.

The angles at every vertex add up to $2\pi$, and the hull is convex at every edge. Weights for the
vertices and for the edges combine these conditions into one inequality for a sum over the
triangles, in which the term of a triangle depends only on its three sides. If upper bounds for the
terms are too small together, then no configuration has this triangulation. Opposite edges have the
same length, so one weight and one bound for each pair of opposite edges or triangles are enough.

With weights that depend only on the numbers of neighbours of the vertices, this inequality leaves
finitely many triangulations of the projective plane, which a search finds. For each of them except
that of $X$, further inequalities of the same kind show that no configuration has it. For the
triangulation of $X$, they show that the edges have nearly the same lengths as those of $X$. There
the condition that the angles at the vertices add up to $2\pi$ shows that $Y$ and $X$ have the same
lengths of the edges.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check. The
programs that found the data are not trusted and are not part of the proof. The README of each case
describes the ideas in more detail, and its folder `AnalyticArguments` contains the proof in
mathematical language.

## Lean entry points

- `Showcase<n>.lean` in the folder of each case
  ([13](13-Lines/Showcase13.lean), [14](14-Lines/Showcase14.lean), [15](15-Lines/Showcase15.lean),
  [16](16-Lines/Showcase16.lean), [17](17-Lines/Showcase17.lean)): the definitions and the statement
  of the theorem, with `sorry` in place of the proof. Mathlib is its only import.
- `Showcase<n>_WithProofs.lean`
  ([13](13-Lines/Showcase13_WithProofs.lean), [14](14-Lines/Showcase14_WithProofs.lean),
  [15](15-Lines/Showcase15_WithProofs.lean), [16](16-Lines/Showcase16_WithProofs.lean),
  [17](17-Lines/Showcase17_WithProofs.lean)): the same definitions and the same statement with the
  complete proof, followed by a test of its axioms.
- `LeanCode/L<n>/Statement.lean` and `LeanCode/L<n>/Proof.lean` in the folder of each case: the
  theorem in the form of the library, with inner products in place of angles (`L13.Lines13`, …,
  `L17.Lines17`), and the end of its proof (`L13.lines13`, …, `L17.lines17`).
  [Lines/LeastAngle.lean](LeanCode/Lines/LeastAngle.lean) translates it into the statement of the
  showcase file.
- [Lines/GeoAnti.lean](LeanCode/Lines/GeoAnti.lean): the convex hull as a triangulation that is
  invariant under the antipodal map, `Lines.exists_hullA`.
- [Tammes/MainHull.lean](LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Metric.basic`. [Tammes/FaceCov.lean](LeanCode/Tammes/FaceCov.lean): the tables bound the
  functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [Lines/GenStep.lean](LeanCode/Lines/GenStep.lean): the steps of the search are sound,
  `Lines.Gen.runs_ok`.
- [Lines/CertPair.lean](LeanCode/Lines/CertPair.lean): a triangulation is excluded by one
  inequality (`Lines.Pair.one_sound`).
  [Lines/CertPairTree.lean](LeanCode/Lines/CertPairTree.lean): the division of the possible lengths
  into parts (`Lines.Pair.into_of_run`).
- [Lines/Loc.lean](LeanCode/Lines/Loc.lean): uniqueness in a neighbourhood of the best
  configuration, `Lines.LocK.unique_lines`.
- [Lines/Main.lean](LeanCode/Lines/Main.lean): optimality and uniqueness from the parts of the
  proof, `Lines.OpenL.end`.
- `comparator.json` in the folder of each case: Comparator configuration for the theorem and its
  definitions in the two showcase files.

The README of each case lists the entry points of its own proof, and
[LeanCode/README.md](LeanCode/README.md) describes the common libraries.

## Repository layout

| Path | Contents |
| --- | --- |
| [13-Lines](13-Lines), [14-Lines](14-Lines), [15-Lines](15-Lines), [16-Lines](16-Lines), [17-Lines](17-Lines) | One folder for each number of lines. |
| [LeanCode](LeanCode) | The definitions, the checkers and the theorems that are common to all cases: 359 modules in the libraries `Lines`, `Tammes` and `Shared`. |
| [unpack.py](unpack.py) | Writes the data of the certificates into the folders `LeanCode` of the cases and compares all modules with their SHA-256 values. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lean project, the revision of Mathlib and the version of Lean. |

The folder of each case has the same structure:

| Path | Contents |
| --- | --- |
| `README.md` | The theorem in mathematical language and in Lean, the ideas of the proof, and the places of its parts in the Lean code. |
| `Showcase<n>.lean` | The statement of the theorem, with all definitions that it uses. It imports only Mathlib and has `sorry` in place of the proof. |
| `Showcase<n>_WithProofs.lean` | The same statement with its proof. |
| `comparator.json` | Comparator configuration for the theorem and its definitions. |
| `AnalyticArguments` | The proof in mathematical language, as TeX and PDF. |
| `LeanCode` | The readable Lean modules of the case. |
| `Certificates` | The data of the certificates as compressed archives, with a list of SHA-256 values. |
| `Visualization` | The figure, and the program that writes it. |

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](lake-manifest.json). The following commands unpack the data of all cases and
compile the showcase files with everything that they import:

```sh
python3 unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning
```

One case can be built alone. For 16 lines the commands are

```sh
python3 unpack.py 16
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase16 Showcase16_WithProofs
```

Each file `Showcase<n>.lean` produces one expected `sorry` warning. The other warnings concern a
deprecated tactic name, large exponents and an unused name. `unpack.py` needs Python 3 only.
`LEAN_NUM_THREADS` is the number of modules that are compiled at a time. With the option
`--log-level=warning` Lake shows warnings and errors only. Without it Lake also prints many lines
that begin with `PANIC at` and name a file of the compiler: they come from the part of Lean that
translates definitions into executable code, which cannot treat the long stored numbers. The proofs
do not use this code, the kernel checks the numbers themselves, and the build ends without an error.

| Number of lines | Modules of the proof | Archives | Unpacked | Compiled | CPU time of the build | Largest memory |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 1457 | 12.2 MB | 20.1 MB | 1.3 GB | 3.1 h | 7.8 GB |
| 14 | 1292 | 62.5 MB | 103.1 MB | 4.1 GB | 20 h | 8.6 GB |
| 15 | 567 | 16.7 MB | 24.5 MB | 1.2 GB | 4.2 h | 8.8 GB |
| 16 | 285 | 3.2 MB | 5.5 MB | 0.7 GB | 68 min | 7.6 GB |
| 17 | 5665 | 276.7 MB | 526.0 MB | 5.8 GB | 40 h | 10.3 GB |

The second column counts the modules of this repository that the showcase file with the proof
imports, together with this file. The column "Compiled" gives the disk space of the compiled files,
without Mathlib. The largest memory is that of the process that needs most; it includes the compiled
files that the process maps into its memory. The CPU time and the memory were measured on a server
that ran other jobs. The program `leanchecker` of Lean has sent all compiled modules of the
five cases through the kernel once more and accepted all of them; the times of the single modules add
up to 72 hours.

## Background

* J. H. Conway, R. H. Hardin and N. J. A. Sloane found the arrangements numerically: *Packing lines,
  planes, etc.: packings in Grassmannian spaces*, Experimental Mathematics 5 (1996), 139–159,
  [arXiv:math/0208004](https://arxiv.org/abs/math/0208004), with a
  [table of coordinates](https://neilsloane.com/grass/dim3/).
* Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr and Mitchell A. Taylor solved the
  cases of at most 12 lines: [Small real projective codes](https://hexagonmath.org/2611.01288v1),
  November 2026, with a Lean formalization in the repository
  [line-packings](https://github.com/henrycohn/line-packings).

A large part of the common library was written for the
[Lean proofs of the Tammes problem](https://github.com/lkryvono/Tammes-15-to-23-Points), which treat
points on the sphere in place of lines.

## The reference proofs

Earlier computer-assisted proofs of the five theorems, with programs that verify their own
certificates, preceded the formalization. The Lean proofs follow their plan: the triangulation that
is invariant under the antipodal map, the inequality for a triangulation with weights that take the
convexity at the edges into account, the reduction to finitely many triangulations of the projective
plane, and the comparison near the best configuration. The computations were made anew for the kernel
of Lean, and none of the programs of the reference proofs is used. All weights are new. The list of
triangulations, which comes from a program for the generation of graphs there, is replaced by a
search in the kernel. The README of each case says more about the differences.
