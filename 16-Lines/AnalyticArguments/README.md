# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the arguments, the exact statements that the finite computations establish, and the names of the Lean theorems. |

The text covers the case of 16 lines from the beginning to the end.

* Section 1 states the theorem, which is the statement of [Showcase16.lean](../Showcase16.lean), and describes
  the configuration. Lean files: `Statement`, `Exact`.
* Section 2 passes from the lines to the points where they meet the unit sphere, and to a triangulation of the
  sphere that is invariant under the antipodal map. Lean files: `Lines/GeoAnti`, `Lines/GeoPair`,
  `Tammes/Geo…`.
* Section 3 proves the inequality for a triangulation and reduces it to finitely many sums of integers from a
  table. Lean files: `Tammes/MainHull`, `Tammes/Face…`, `Lines/CertModel`.
* Section 4 derives the first consequences: there are no 17 lines, every vertex has between four and seven
  neighbours, every closed path of three edges is a triangle, and no path of three edges leads to the antipode.
  Lean files: `More`, `Ess`, `Tammes/Deg…`, `Lines/GeoEss`.
* Section 5 gives the neighbourhood of every vertex a price. Lean files: `Lines/Price…`, `P…`, `Empty…`.
* Section 6 describes the complete search for the triangulations of the projective plane that stay within their
  budget. It leaves 188 triangulations. Lean files: `Lines/Gen…`, `Gen…`.
* Section 7 defines the certificates for a single triangulation and the subdivision into boxes of edge lengths.
  Lean files: `Lines/Cert…`.
* Section 8 applies them: 187 of the triangulations do not occur, and a best configuration with the
  triangulation of $X$ is close to $X$. Lean files: `COut`, `CEnd`.
* Section 9 proves the uniqueness of $X$ in its neighbourhood from the sums of the angles at the vertices, and
  completes the proof of the theorem. Lean files: `Lines/Loc`, `Loc`.
* Section 10 gives the sizes of the finite checks.

The common libraries are in the folder [LeanCode](../../LeanCode/README.md) of the repository, the files for
16 lines are in [LeanCode](../LeanCode/README.md) and [Certificates](../Certificates/README.md) of this folder.
To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
