# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments, the exact statements that the finite computations establish, and the names of the Lean theorems. |

The text covers the case of 13 lines from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase13.lean](../Showcase13.lean), and proves that
  the configuration exists. Lean files: `Statement`, `RefD`, `Ref`.
* Section 2 passes from the lines to the points where they meet the unit sphere, and to a triangulation of the
  sphere that is invariant under the antipodal map. Lean files: `Lines/GeoAnti`, `Lines/GeoPair`,
  `Tammes/Geo…`.
* Section 3 proves the inequality for a triangulation and reduces it to finitely many sums of integers from a
  table. Lean files: `Tammes/MainHull`, `Tammes/Face…`, `Lines/CertModel`.
* Section 4 derives the first consequences: there are no 14 lines at the angle $\arccos c_0$, every vertex has
  between three and nine neighbours, a closed path of three edges is a triangle or runs around a vertex with three
  neighbours, and only few combinations of small numbers of neighbours occur. Lean files: `None14`, `N14…`,
  `More`, `Fours`, `Diamond`, `Tammes/GeoClique3`.
* Section 5 determines the possible lists of the numbers of neighbours, with prices for the neighbourhoods of the
  vertices. Lean files: `Cuts`, `Classes`, `Lines/Price…`, `Empty0`.
* Section 6 bounds the sum of the lengths of all edges, and the lengths that parts of a triangulation need. Lean
  files: `Budget`, `Stars`, `Len`, `Lines/GenLen`.
* Section 7 describes the complete search for the triangulations of the projective plane that stay within their
  budget and contain none of the excluded small maps. It leaves 195 triangulations. Lean files: `Lines/Forbid…`,
  `Lines/Gen…`, `Lines/Srch…`, `Fam…`, `Fm…`, `N3…`, `N4…`, `N5…`, `S3…`, `S4…`, `S5…`, `Jn…`, `Gen`.
* Section 8 defines the certificates for a single triangulation and the subdivision into boxes of edge lengths,
  and applies them: 194 of the triangulations do not occur, and a best configuration with the triangulation
  of $X$ is close to $X$. Lean files: `Lines/Cert…`, `COut`, `CEnd`.
* Section 9 proves the uniqueness of $X$ in its neighbourhood from the sums of the angles at the vertices. Lean
  files: `Lines/Loc`, `Loc`.
* Section 10 completes the proof of the theorem. Lean files: `End`, `Proof`.

The common libraries are in the folder [LeanCode](../../LeanCode/README.md) of the repository, the files for
13 lines are in [LeanCode](../LeanCode/README.md) and [Certificates](../Certificates/README.md) of this folder.
To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
