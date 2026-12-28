# LeanCode

The readable Lean modules of the proof for 13 lines. They form, together with the data modules of
[Certificates](../Certificates), the library `L13`: 65 modules are stored here as they are, and `unpack.py`
writes the data modules into the same folder. The definitions, the checkers and the general theorems are in
the folder [LeanCode](../../LeanCode) of the repository.

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Statement](L13/Statement.lean) | The configuration $X(c)$ and the theorem in terms of inner products. | `L13.Lines13` |
| [RefD](L13/RefD.lean), [Ref](L13/Ref.lean) | The equation for $c$ has a solution, and the inner products of the vectors of $X(c)$, by computations with polynomials in $c$. | `L13.exists_root`, `L13.Root.isX` |
| [Map](L13/Map.lean) | A triangulation of the hull of $X$ and the opposite points. | `L13.faces` |
| [Base](L13/Base.lean) | The rational number $c_0=0.7681374$, slightly larger than the cosine $c$ of the least angle. | `L13.c0_lt_one` |
| [More](L13/More.lean) | Every vertex of the hull has between three and nine neighbours; a cycle of three edges is a triangle or runs around a vertex with three neighbours; the 20 possible combinations of the numbers of neighbours around such a vertex. | `L13.degrees`, `L13.clique3`, `L13.tip` |
| [Fours](L13/Fours.lean), [Diamond](L13/Diamond.lean) | A vertex with four, five or six neighbours has at most one, two or three neighbours with four neighbours; the four corners of two adjacent triangles have together at least 19 neighbours, if none of them has three. | `L13.Fours.neighbours`, `L13.Diamond.sum19` |
| [Budget](L13/Budget.lean), [Stars](L13/Stars.lean), [SparseL](L13/SparseL.lean), [LenK](L13/LenK.lean), [Len](L13/Len.lean) | The budget for the lengths of all edges, the lengths that the triangles around a vertex and the paths from a point to its antipode need, and the end of a branch of the search by this budget. | `Rows.Budget13.budget`, `L13.Gen.exits_sound` |
| [Cuts](L13/Cuts.lean), [Classes](L13/Classes.lean) | The possible lists of the numbers of lines with three, four, …, nine neighbours: 144 lists remain. | `L13.classes` |
| [Main](L13/Main.lean), [Facts](L13/Facts.lean) | The theorem from its parts: the facts before the search, the search, and the certificates. | `L13.known`, `L13.lines13_of_rest` |
| [Forbid](L13/Forbid.lean), [ForbidK](L13/ForbidK.lean), [ForbidFast](L13/ForbidFast.lean), [ForbidFK](L13/ForbidFK.lean), [ForbidG](L13/ForbidG.lean), [ForbidGK](L13/ForbidGK.lean) | An accepted inequality excludes a small map at the angle $\arccos c_0$. | `L13.Gb.blkG_ok` |
| [Fam3](L13/Fam3.lean), [Fam4](L13/Fam4.lean), [Fam5](L13/Fam5.lean) with [Fam3K](L13/Fam3K.lean), [Fam3G](L13/Fam3G.lean), [Fam3GK](L13/Fam3GK.lean) and so on | The three families: 70, 64 and 10 lists of the numbers of lines with three, four, …, nine neighbours. The small maps are excluded for all lists of a family at once. | `L13.Fam4.part` |
| [Fm3](L13/Fm3.lean), [Fm4](L13/Fm4.lean), [Fm5](L13/Fm5.lean) with [Fm3K](L13/Fm3K.lean), [Fm3d](L13/Fm3d.lean), [Fm3jK](L13/Fm3jK.lean), [Fm3o](L13/Fm3o.lean), [Fm3oK](L13/Fm3oK.lean) and so on | One search for each family: its beginning and its ends (`Fm3K`, `Fm3jK`), the partial triangulations that were treated before (`Fm3d`), and the order of the neighbourhoods of the first vertex (`Fm3oK`, `Fm3o`). | `L13.Fm4.un`, `L13.Fm4.fin` |
| [Goal](L13/Goal.lean), [Gen](L13/Gen.lean) | The result: every triangulation that can occur is that of $X$ or one of 194 others. | `L13.Gen.search` |
| [COut](L13/COut.lean) | The other triangulations do not occur. | `L13.COut.out` |
| [CEnd](L13/CEnd.lean) | If $Y$ has the triangulation of $X$, then its inner products at the edges are close to those of $X$. | `L13.CEnd.near` |
| [LocK](L13/LocK.lean), [Loc](L13/Loc.lean) | In the neighbourhood of $X$ there is no other configuration. | `L13.IsX.local_unique` |
| [N14LenK](L13/N14LenK.lean), [N14Len](L13/N14Len.lean), [N14](L13/N14.lean), [None14](L13/None14.lean) | There are no 14 lines with angles of at least $\arccos c_0$. | `L13.no14` |
| [End](L13/End.lean), [Proof](L13/Proof.lean) | The end of the proof. | `L13.lines13` |

The facts about 14 and 15 lines that `None14` uses are in the library `Shared` of the folder
[LeanCode](../../LeanCode) of the repository: the triangulation of the hull of 14 and of 15 lines
([L14/Facts](../../LeanCode/Shared/L14/Facts.lean),
[L15/Facts](../../LeanCode/Shared/L15/Facts.lean)), and that there are no 15 lines at the angle for
14 lines ([L14/None15](../../LeanCode/Shared/L14/None15.lean), `L14.no15`) and no 16 lines at the
angle for 15 lines ([L15/More](../../LeanCode/Shared/L15/More.lean), `L15.none16`).

The showcase file [Showcase13_WithProofs.lean](../Showcase13_WithProofs.lean) imports `L13.Proof` and
translates `L13.lines13` into angles.
