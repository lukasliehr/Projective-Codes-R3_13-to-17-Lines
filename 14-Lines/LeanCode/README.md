# LeanCode

The readable Lean modules of the proof for 14 lines. They form, together with the data modules of
[Certificates](../Certificates), the library `L14`: 33 modules are stored here as they are, and
`unpack.py` writes the data modules into the same folder. The modules `Base`, `Budget`, `Diamond`,
`Facts`, `Fours`, `LenK`, `Map`, `More`, `N15`, `N15Len`, `N15LenK`, `None15` and `SparseL` are in
the library `Shared` of this folder, because other cases use them, too. The definitions, the
checkers and the general theorems are in the folder [LeanCode](../../LeanCode) of the repository.

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Statement](L14/Statement.lean) | The table of the coordinates of $X$, and the theorem in terms of inner products. | `L14.Lines14` |
| [RefD](L14/RefD.lean), [RefA](L14/RefA.lean), [RefB](L14/RefB.lean), [RefC](L14/RefC.lean), [Ref](L14/Ref.lean) | The best configuration exists: near the table there is a solution of the 26 equations for the lines at the least angle. | `L14.exists_X` |
| [Map](../../LeanCode/Shared/L14/Map.lean) | The triangulation of the hull of $X$ and the opposite points. | `L14.faces` |
| [Base](../../LeanCode/Shared/L14/Base.lean) | The rational number $c_0=0.7806222$, slightly larger than the cosine $c$ of the least angle. | `L14.c0_lt_one` |
| [More](../../LeanCode/Shared/L14/More.lean) | Every vertex of the hull has between three and nine neighbours; a cycle of three edges is a triangle or runs around a vertex with three neighbours; the 18 possible combinations of the numbers of neighbours around such a vertex. | `L14.degrees`, `L14.clique3`, `L14.tip` |
| [Fours](../../LeanCode/Shared/L14/Fours.lean), [Diamond](../../LeanCode/Shared/L14/Diamond.lean) | A vertex with four, five or six neighbours has at most one, two or three neighbours with four neighbours; the four corners of two adjacent triangles have together at least 19 neighbours, if none of them has three. | `L14.Fours.neighbours`, `L14.Diamond.sum19` |
| [Budget](../../LeanCode/Shared/L14/Budget.lean), [Stars](L14/Stars.lean), [SparseL](../../LeanCode/Shared/L14/SparseL.lean), [LenK](../../LeanCode/Shared/L14/LenK.lean), [Len](L14/Len.lean) | The budget for the lengths of all edges, the lengths that the triangles around a vertex and the paths from a point to its antipode need, and the end of a branch of the search by this budget. | `Rows.Budget14.budget`, `L14.Gen.exits_sound` |
| [Cuts](L14/Cuts.lean), [Classes](L14/Classes.lean) | The possible lists of the numbers of lines with three, four, …, nine neighbours: 110 lists remain. | `L14.classes` |
| [Main](L14/Main.lean), [Facts](../../LeanCode/Shared/L14/Facts.lean) | The theorem from its parts, and the facts before the search. | `L14.known`, `L14.lines14_of_parts` |
| [Forbid](L14/Forbid.lean), [ForbidK](L14/ForbidK.lean) | An accepted inequality excludes a small map at the angle $\arccos c_0$. | `L14.Fb.part` |
| [SrF](L14/SrF.lean), [SrFK](L14/SrFK.lean) | The search for the 60 lists with least number of neighbours four: its beginning and its ends. | `L14.SrF.un`, `L14.SrF.fin` |
| [SrA](L14/SrA.lean), [SrAK](L14/SrAK.lean) | The same for the 50 other lists, with one search for each and with small maps. | `L14.SrA.un`, `L14.SrA.fin` |
| [Gen](L14/Gen.lean) | The result: every triangulation that can occur is that of $X$ or one of 2,516 others. | `L14.Gen.search` |
| [COut](L14/COut.lean) | The other triangulations do not occur. | `L14.COut.out` |
| [CBestCover](L14/CBestCover.lean), [CBestRegions](L14/CBestRegions.lean) | If $Y$ has the triangulation of $X$, then its inner products at the edges are in one of 291 regions; what follows in each of them. | `L14.CBestCover.cover`, `L14.CBestRegions.fin` |
| [RegionA](L14/RegionA.lean), [RegionB](L14/RegionB.lean), [RegionD](L14/RegionD.lean) with [RegInstA](L14/RegInstA.lean), [RegInstB](L14/RegInstB.lean), [RegInstD](L14/RegInstD.lean) | From the three regions around $X$ to a smaller one. | `L14.IsX.regionA` |
| [LocK](L14/LocK.lean), [Loc](L14/Loc.lean) | In the smaller neighbourhood of $X$ there is no other configuration. | `L14.IsX.local_unique` |
| [CEnd](L14/CEnd.lean) | Every configuration with the triangulation of $X$ is congruent to $X$. | `L14.CEnd.fin` |
| [N15LenK](../../LeanCode/Shared/L14/N15LenK.lean), [N15Len](../../LeanCode/Shared/L14/N15Len.lean), [N15](../../LeanCode/Shared/L14/N15.lean), [None15](../../LeanCode/Shared/L14/None15.lean) | There are no 15 lines with angles of at least $\arccos c_0$. | `L14.no15` |
| [End](L14/End.lean), [Proof](L14/Proof.lean) | The end of the proof. | `L14.lines14` |

The facts about 15 lines that `None15` uses are in the library `Shared` of the folder
[LeanCode](../../LeanCode) of the repository: the triangulation of the hull of 15 lines
([L15/Facts](../../LeanCode/Shared/L15/Facts.lean)), and that there are no 16 lines at the angle for 15 lines
([L15/More](../../LeanCode/Shared/L15/More.lean), `L15.none16`).

The showcase file [Showcase14_WithProofs.lean](../Showcase14_WithProofs.lean) imports `L14.Proof` and
translates `L14.lines14` into angles.
