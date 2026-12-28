# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments, the exact statements that the finite computations establish, and the names of the Lean theorems. |

The text covers the case of 14 lines from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase14.lean](../Showcase14.lean), and proves that
  the configuration exists. Lean files: `Statement`, `RefA` to `RefD`, `Ref`.
* Section 2 passes from the lines to the points where they meet the unit sphere, and to a triangulation of the
  sphere that is invariant under the antipodal map. Lean files: `Lines/GeoAnti`, `Lines/GeoPair`,
  `Tammes/Geo…`.
* Section 3 proves the inequality for a triangulation and reduces it to finitely many sums of integers from a
  table. Lean files: `Tammes/MainHull`, `Tammes/Face…`, `Lines/CertModel`.
* Section 4 derives the first consequences: there are no 15 lines at the angle $\arccos c_0$, every vertex has
  between three and nine neighbours, a closed path of three edges is a triangle or runs around a vertex with three
  neighbours, and only few combinations of small numbers of neighbours occur. Lean files: `None15`, `N15…`,
  `More`, `Fours`, `Diamond`, `Tammes/GeoClique3`.
* Section 5 assigns prices to the neighbourhoods of the vertices. Lean files: `Lines/Price…`, `Empty…`.
* Section 6 determines the possible lists of the numbers of neighbours: 110 remain. Lean files: `Cuts`, `Classes`.
* Section 7 describes the complete search for the triangulations of the projective plane, and the common search
  for several lists. Lean files: `Lines/Gen…`, `Lines/Srch…`.
* Section 8 contains the reasons for which a partial triangulation is not continued: the budget for the lengths, and the
  small maps that do not occur. The search leaves 2,517 triangulations. Lean files: `Lines/GenLen`, `Budget`, `Stars`,
  `Len`, `Lines/Forbid…`, `NgA…`, `SrF…`, `SrA…`, `Gen`.
* Section 9 defines the certificates for a single triangulation and the subdivision into boxes of edge lengths, and
  applies them to the 2,516 triangulations that do not occur. For the triangulation of $X$ it explains the choice of
  the labels by the symmetries. Lean files: `Lines/Cert…`, `COut`, `CBest…`.
* Section 10 proves the uniqueness of $X$ in its neighbourhood from the sums of the angles at the vertices. Lean
  files: `Lines/Loc`, `Loc`.
* Section 11 treats the regions to which the certificates lead: three around $X$, which shrink to this neighbourhood,
  and 288 that contain no configuration. Lean files: `Lines/CertRegion…`, `RegionA`, `RegionB`, `RegionD`, `CellE…`,
  `CellO…`, `CBestRegions`.
* Section 12 completes the proof of the theorem. Lean files: `CEnd`, `End`, `Proof`.

The common libraries are in the folder [LeanCode](../../LeanCode/README.md) of the repository, the files for
14 lines are in [LeanCode](../LeanCode/README.md) and [Certificates](../Certificates/README.md) of this folder.
To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
