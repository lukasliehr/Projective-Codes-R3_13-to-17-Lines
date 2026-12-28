# LeanCode

The readable Lean modules of the proof for 17 lines. They form, together with the data modules of
[Certificates](../Certificates), the library `L17`: 81 modules are stored here as they are, and `unpack.py`
writes the data modules into the same folder. The definitions, the checkers and the general theorems are in
the folder [LeanCode](../../LeanCode) of the repository.

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Statement](L17/Statement.lean) | The table of the coordinates of $X$, and the theorem in terms of inner products. | `L17.Lines17` |
| [RefD](L17/RefD.lean), [RefA](L17/RefA.lean), [RefB](L17/RefB.lean), [RefC](L17/RefC.lean), [Ref](L17/Ref.lean) | The best configuration exists: near the table there is a solution of the 32 equations for the lines at the least angle. | `L17.exists_X` |
| [Map0](L17/Map0.lean), [Map1](L17/Map1.lean), [Map2](L17/Map2.lean), [Map3](L17/Map3.lean) | Four labelled triangulations of the hull of $X$ and the opposite points; up to relabelling there are two. | `L17.V0.faces`, …, `L17.V3.faces` |
| [Base](L17/Base.lean) | The rational number $c_0=0.8167897$, slightly larger than the cosine $c$ of the least angle. | `L17.c0_lt_one` |
| [More](L17/More.lean) | Every vertex of the hull has between three and nine neighbours; a cycle of three edges is a triangle or runs around a vertex with three neighbours; the 22 possible combinations of the numbers of neighbours around such a vertex. | `L17.degrees`, `L17.clique3`, `L17.tip` |
| [Fours](L17/Fours.lean), [Diamond](L17/Diamond.lean) | A vertex with four, five or six neighbours has at most one, two or three neighbours with four neighbours; the four corners of two adjacent triangles have together at least 19 neighbours, if none of them has three. | `L17.Fours.neighbours`, `L17.Diamond.sum19` |
| [Budget](L17/Budget.lean), [Stars](L17/Stars.lean), [SparseL](L17/SparseL.lean), [LenK](L17/LenK.lean), [Len](L17/Len.lean) | The budget for the lengths of all edges, the lengths that the triangles around a vertex and the paths from a point to its antipode need, and the end of a branch of the search by this budget. | `Rows.Budget17.budget`, `L17.Gen.exits_sound` |
| [Cuts](L17/Cuts.lean), [Classes](L17/Classes.lean) | The possible lists of the numbers of lines with three, four, …, nine neighbours: 258 lists remain. | `L17.classes` |
| [Main](L17/Main.lean), [Facts](L17/Facts.lean) | The theorem from its parts, and the facts before the search. | `L17.known`, `L17.lines17_of_parts` |
| [Forbid](L17/Forbid.lean), [ForbidK](L17/ForbidK.lean), [ForbidFast](L17/ForbidFast.lean), [ForbidFK](L17/ForbidFK.lean), [ForbidG](L17/ForbidG.lean), [ForbidGK](L17/ForbidGK.lean), [ForbidH](L17/ForbidH.lean), [ForbidHK](L17/ForbidHK.lean) | An accepted inequality excludes a small map at the angle $\arccos c_0$. | `L17.Gb.blkG_ok` |
| [Fam3](L17/Fam3.lean), [Fam4](L17/Fam4.lean), [Fam5](L17/Fam5.lean) with [Fam4K](L17/Fam4K.lean), [Fam4G](L17/Fam4G.lean), [Fam4GK](L17/Fam4GK.lean), [Fam4H](L17/Fam4H.lean), [Fam4HK](L17/Fam4HK.lean) and so on | The three families: 118, 119 and 21 lists of the numbers of lines with three, four, …, nine neighbours. The small maps are excluded for all lists of a family at once. | `L17.Fam4.part` |
| [Fm3](L17/Fm3.lean), [Fm4](L17/Fm4.lean), [Fm5](L17/Fm5.lean) with [Fm4K](L17/Fm4K.lean), [Fm4d](L17/Fm4d.lean), [Fm4jK](L17/Fm4jK.lean), [Fm4o](L17/Fm4o.lean), [Fm4oK](L17/Fm4oK.lean) and so on | One search for each family: its beginning and its ends (`Fm4K`, `Fm4jK`), the partial triangulations that were treated before (`Fm4d`), and the order of the neighbourhoods of the first vertex (`Fm4oK`, `Fm4o`). | `L17.Fm4.un`, `L17.Fm4.fin` |
| [Goal](L17/Goal.lean), [Gen](L17/Gen.lean) | The result: every triangulation that can occur is one of the two triangulations of $X$ or one of 1,413 others. | `L17.Gen.search` |
| [COut](L17/COut.lean) | The other triangulations do not occur. | `L17.COut.out` |
| [CEnd0](L17/CEnd0.lean), [CEnd1](L17/CEnd1.lean) | If $Y$ has a triangulation of $X$, then its inner products at the edges are close to those of $X$. | `L17.fin0`, `L17.fin1` |
| [Region0](L17/Region0.lean), [RegInst0](L17/RegInst0.lean) and so on up to 3 | From these four neighbourhoods to a smaller one. | `L17.IsX.region0` |
| [LocK0](L17/LocK0.lean), …, [LocK3](L17/LocK3.lean), [Loc](L17/Loc.lean) | In the smaller neighbourhood of $X$ there is no other configuration. | `L17.IsX.local_unique0` |
| [None18K](L17/None18K.lean), [None18](L17/None18.lean) | There are no 18 lines with angles of at least $\arccos c_0$. | `L17.none18` |
| [End](L17/End.lean), [Proof](L17/Proof.lean) | The end of the proof. | `L17.lines17` |

The showcase file [Showcase17_WithProofs.lean](../Showcase17_WithProofs.lean) imports `L17.Proof` and
translates `L17.lines17` into angles.
