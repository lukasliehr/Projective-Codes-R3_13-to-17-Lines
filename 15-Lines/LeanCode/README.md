# LeanCode

The readable Lean modules of the proof for 15 lines. They form, together with the data modules of
[Certificates](../Certificates), the library `L15`: 16 modules are stored here as they are, and
`unpack.py` writes the 377 data modules into the same folder. The definitions, the checkers and the
general theorems are in the folder [LeanCode](../../LeanCode) of the repository. The modules `Base`,
`Diamond`, `Facts`, `Fours`, `Map` and `More` are in the library `Shared` of this folder, because
other cases use them, too.

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Statement](L15/Statement.lean) | The configuration $X(c)$, the three pentagons, and the theorem in terms of inner products. | `L15.Lines15` |
| [Num](L15/Num.lean), [Exact](L15/Exact.lean) | The equation for $c$ has a solution, and the inner products of the vectors of $X(c)$. | `L15.exists_root`, `L15.inner_eq` |
| [Map](../../LeanCode/Shared/L15/Map.lean), [IsX](L15/IsX.lean) | The triangulation of the hull of $X$ and the opposite points, the lines at the least angle, and the decimals of the coordinates. | `L15.Root.isX` |
| [Base](../../LeanCode/Shared/L15/Base.lean) | The rational number $c_0=0.7865586$, slightly larger than the cosine $c$ of the least angle. | `L15.c0_lt_one` |
| [More](../../LeanCode/Shared/L15/More.lean) | There are no 16 lines with $\lvert\langle x_i,x_j\rangle\rvert\le c_0$; every vertex of the hull has between four and eight neighbours; every cycle of three edges is a triangle. | `L15.none16`, `L15.degrees`, `L15.clique` |
| [Fours](../../LeanCode/Shared/L15/Fours.lean), [Diamond](../../LeanCode/Shared/L15/Diamond.lean) | A vertex with four, five or six neighbours has at most one, two or three neighbours with four neighbours; the four corners of two adjacent triangles have together at least 19 neighbours. | `L15.Fours.neighbours`, `L15.Diamond.sum19` |
| [P3](L15/P3.lean) | A condition on the numbers of neighbours under which there is no path of three edges from a point to its antipode. | `L15.P3.no_path3` |
| [Classes](L15/Classes.lean) | The 128 possible lists of the numbers of lines with four, five, six, seven and eight neighbours; 93 of them are excluded. | `L15.classes` |
| [Main](L15/Main.lean), [Facts](../../LeanCode/Shared/L15/Facts.lean) | The theorem from its parts: the facts before the search, the search, and the certificates. | `L15.known`, `L15.lines15_of_rest` |
| [GenB](L15/GenB.lean), [Gen](L15/Gen.lean) | The search: every triangulation that can occur is that of $X$ or one of 3,603 others. | `L15.Gen.search` |
| [COut](L15/COut.lean) | The 3,603 other triangulations do not occur. | `L15.COut.out` |
| [CEnd](L15/CEnd.lean) | If $Y$ has the triangulation of $X$, then its inner products at the edges are close to those of $X$. | `L15.CEnd.near` |
| [LocK](L15/LocK.lean), [Loc](L15/Loc.lean) | In the neighbourhood of $X$ there is no other configuration. | `L15.IsX.local_unique` |
| [End](L15/End.lean), [Proof](L15/Proof.lean) | The end of the proof. | `L15.lines15` |

The showcase file [Showcase15_WithProofs.lean](../Showcase15_WithProofs.lean) imports `L15.Proof` and
translates `L15.lines15` into angles.
