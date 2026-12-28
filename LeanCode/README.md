# LeanCode

The parts of the proof that are the same for every number of lines, 359 modules with 54,748 lines.
They form the libraries [Lines](Lines), [Tammes](Tammes) and [Shared](Shared); the module
`Lines.Model` is the file `Lines/Model.lean`. The modules that belong to one number $n$ of lines are
in the folders `n-Lines/LeanCode`, and the exact data on which the checkers of these libraries are
evaluated are in `n-Lines/Certificates`.

`Tammes` treats points on the unit sphere and triangulations of the sphere. It was written for the
[Lean proofs of the Tammes problem](https://github.com/lkryvono/Tammes-15-to-23-Points) and contains here only
the modules that the proofs for lines use. `Lines` contains what is new for lines: a set of $n$ lines is
treated as a set of $2n$ points that is invariant under the antipodal map.

## The library `Lines`

| Topic | Modules | Number | Contents |
| --- | --- | ---: | --- |
| Definitions | `Model`, `LeastAngle`, `MainDef` | 3 | Lines given by unit vectors with $\lvert\langle x_i,x_j\rangle\rvert\le c$ (`Lines.SepL`), congruent sets of lines (`Lines.CongruentL`), the $2n$ points of $n$ lines (`Lines.lift`); the translation between inner products and angles. |
| Geometry | `Geo…` | 6 | The convex hull with a triangulation that is invariant under the antipodal map (`Lines.exists_hullA`). Opposite vertices have no common neighbour. Paths of edges from a point to its antipode have at least the length $\pi$ (`Lines.Anti.path_len`), and there is no such path with three edges, if a certificate is given (`Lines.no_path3`). |
| Small maps | `Forbid…`, `Binary` | 48 | A few triangles with the numbers of neighbours of some vertices, and one inequality which shows that they are not a part of the triangulation of any configuration (`Lines.Forbid.rowOK_sound`, `Lines.Forbid.G.blkG_sound`). `Binary` reads the stored numbers from files. |
| Stars of low degree | `Four…`, `Diamond`, `Deg…` | 14 | Conditions on the numbers of neighbours of adjacent vertices, from inequalities for a few triangles around one vertex: how many neighbours with four neighbours a vertex can have (`Lines.Fours.Certificates.neighbours`), and which neighbourhoods do not occur (`Lines.Word.bad`). |
| Lengths of the edges | `SparseL…`, `Total`, `Star` | 5 | An upper bound for the sum of the lengths of all edges, and lower bounds for the edges around a vertex and along a path to the antipode. A part of a triangulation that needs more than the budget does not occur (`Rows.Sparse.okL_sound`). |
| The best configuration | `Ref…` | 3 | A configuration whose coordinates are given by a root of a polynomial: the root exists, and the inner products follow from computations with polynomials (`Lines.RefPoly.refL`). |
| Prices | `Price…` | 8 | The numbers of lines with each number of neighbours (`Lines.Price.cover`), and prices for the neighbourhoods of the vertices with a budget for all $n$ lines (`Lines.Price.prices_of`). |
| Search | `Gen…`, `Srch…` | 38 | A checker that replays a stored search over all triangulations of the projective plane with given numbers of vertices of each degree, with its soundness theorems (`Lines.Gen.runs_ok`, `Lines.Gen.unit_ok`). |
| Certificates for one triangulation | `Cert…` | 30 | A certificate has one weight for each line, one multiplier for each pair of opposite edges and one bound for each pair of opposite triangles. It shows that a triangulation, or a box of edge lengths of a triangulation, does not occur (`Lines.Pair.one_sound`). Trees of boxes lead to a contradiction or to a neighbourhood of the best configuration (`Lines.Pair.into_of_run`). |
| Local uniqueness | `Loc`, `LocK` | 5 | In a neighbourhood of the best configuration there is no other one (`Lines.LocK.unique_lines`). |
| Triples of lines | `Triple…` | 4 | An upper bound for the number of lines at an angle from polynomials in the three inner products of a triple of lines (`Lines.TriK.no_lines`). |
| Assembly | `Main…`, `NoneEnd` | 4 | Optimality and uniqueness from the parts of the proof (`Lines.OpenL.end`). |

## The library `Tammes`

| Topic | Modules | Number | Contents |
| --- | --- | ---: | --- |
| Definitions | `Model`, `LeastDistance`, `Lib` | 3 | Points of the unit sphere with inner products at most $c$ (`Tammes.Sep`), and decimals of an angle in degrees. `Lib` lists the modules of Mathlib that the library imports. |
| Convex hull | `Geo…` | 14 | The convex hull of a configuration that admits no further point: its faces, cut into triangles, form a triangulation of the sphere (`Tammes.IsHull`, `Tammes.exists_hull`). The half angles of a spherical triangle and the sums of the angles at a vertex. If every vertex has at least four neighbours and a few numerical bounds hold, then every cycle of three edges is a triangle of the hull (`Tammes.IsHull.cliqueP`). |
| One triangle | `Face…` (without `FaceCol…`) | 12 | The angle functions of one side of a spherical triangle, bounds of their second derivatives, and tables of bounds on a grid. A table that passes the checks bounds the functions for all triangles that occur (`Tammes.FaceK.Tab.cov`). |
| Basic inequality | `MainHull`, `MainGrid`, `MainRow`, `MainCol`, `FaceCol…` | 6 | The sum over all triangles of a hull with weights at the vertices and multipliers at the edges (`Tammes.Metric.basic`), and bounds for one triangle from the tables (`Tammes.Grid.Cov.grid`, `Tammes.sum_colours`). |
| Degrees | `Deg…`, `Star…` | 18 | Conditions on weights which show that there is no configuration with one more point (`Tammes.SatQ.none`) and that the degrees of the vertices are bounded (`Tammes.mark_hub`, `Tammes.no_pair`). |
| Neighbourhoods of the vertices | `Gen…`, `Wide…` | 8 | The neighbours of a vertex in cyclic order as words, prices of such words, and the translation of a stored list of triangles into a triangulation. `GenText` reads compressed data. |
| Certificates for one triangulation | `Cert…`, `MainRun`, `MainEnds`, `MainBlk…` | 26 | Packed tables, the arithmetic of the certificates with long natural numbers, and its soundness. The certificates of the library `Lines` use these modules. |
| Reference configuration, local uniqueness | `Loc…`, `Ref…` | 31 | The best configuration near a table of coordinates (`Tammes.RefK.IsRef`), and weighted sums of the angles at the vertices along a path between two configurations. |
| Assembly | `Main` | 1 | The parts of a proof for points on the sphere (`Tammes.Open`). |

## The library `Shared`

The proof for $n$ lines uses that there are no $n+1$ lines at the same angle. For 13 lines this
needs facts about 14 and 15 lines. No case imports the modules of another case, so these facts are
in a library of their own, which the proofs for 13, 14 and 15 lines use: 64 modules about 14 lines
in [Shared/L14](Shared/L14) and 8 modules about 15 lines in [Shared/L15](Shared/L15). They contain
the triangulation of the hull (`L14.known`, `L15.known`) and the theorems that there are no 15 lines
at the angle for 14 lines (`L14.no15`) and no 16 lines at the angle for 15 lines (`L15.none16`). The
53 data modules among them are in the archives of [Certificates](Certificates), and `unpack.py`
writes them into the folders.

## Building

The modules are built together with a case. In the main folder of the repository, after `python3 unpack.py`
and `lake exe cache get`, the commands

```sh
lake build --log-level=warning
lake build --log-level=warning Showcase16 Showcase16_WithProofs
```

build all cases or, for example, the case of 16 lines. With the option `--log-level=warning` Lake shows
warnings and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name a file
of the compiler: they come from the part of Lean that translates definitions into executable code, which
cannot treat the long stored numbers. The proofs do not use this code, the kernel checks the numbers
themselves, and the build ends without an error.

## Checkers and soundness theorems

A checker is a function with values in `Bool` that computes with natural numbers and integers. A certificate
is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating
the checker; the soundness theorem of the checker turns this into a mathematical statement. The files that
define checkers import only the core of Lean, and most of them have names that end with `K` or `Kernel`. The
commands `gen_data`, `pair_certs`, `packed`, `pack_table` and similar ones write number literals and
definitions, which the kernel checks like every other term. No file uses `native_decide`, `sorry` or an
additional axiom.

[MANIFEST.sha256](MANIFEST.sha256) contains the SHA-256 of every module of the three libraries, and
[unpack.py](../unpack.py) compares the files with it.

## Names in the comments

A line is given by a unit vector `x`, and `τ` is the antipodal map. Triangles of the hull are also called tiles,
oriented edges are called darts, and triangulations are also called maps. The degree of a vertex is the number
of its neighbours, and its star consists of the triangles at the vertex. The coherence of a set of lines is the
largest number `|⟪x, y⟫|` for two of its lines, that is, the cosine of the least angle.
