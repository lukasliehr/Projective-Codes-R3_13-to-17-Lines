# LeanCode

The readable Lean modules of the proof for 16 lines. They form, together with the data modules of
[Certificates](../Certificates), the library `L16`: 16 modules are stored here as they are, and `unpack.py`
writes the 127 data modules into the same folder. The definitions, the checkers and the general theorems are in
the folder [LeanCode](../../LeanCode) of the repository.

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Statement](L16/Statement.lean) | The configuration $X$, the axes of the icosahedron, and the theorem in terms of inner products. | `L16.Lines16` |
| [Exact](L16/Exact.lean) | All inner products of the lines of $X$ in $\mathbb{Q}(\sqrt5)$ up to the lengths of the vectors, and the 30 pairs at the least angle. | `L16.sepX`, `L16.contacts`, `L16.abs_inner` |
| [Base](L16/Base.lean) | The rational number $c_0=0.7946553$, slightly larger than the cosine $c$ of the least angle. | `L16.c0_lt_one` |
| [More](L16/More.lean) | There are no 17 lines with $\lvert\langle x_i,x_j\rangle\rvert\le c_0$; every vertex of the hull has between four and seven neighbours; every cycle of three edges is a triangle. | `L16.none17`, `L16.degrees`, `L16.clique` |
| [Ess](L16/Ess.lean) | There is no path of three edges from a point to its antipode. | `L16.no_path3` |
| [Classes](L16/Classes.lean) | The 40 possible lists of the numbers of lines with four, five, six and seven neighbours; 24 of them are excluded. | `L16.classes` |
| [Main](L16/Main.lean), [Facts](L16/Facts.lean) | The theorem from its parts: the facts before the search, the search, and the certificates. | `L16.c_le_c0`, `L16.known`, `L16.Rest.lines16` |
| [GenB](L16/GenB.lean), [Gen](L16/Gen.lean) | The search: every triangulation that can occur is that of $X$ or one of 187 others. | `L16.Gen.search` |
| [COut](L16/COut.lean) | The 187 other triangulations do not occur. | `L16.COut.out` |
| [CEnd](L16/CEnd.lean) | If $Y$ has the triangulation of $X$, then its inner products at the edges are close to those of $X$. | `L16.CEnd.near` |
| [LocK](L16/LocK.lean), [Loc](L16/Loc.lean) | In the neighbourhood of $X$ there is no other configuration. | `L16.local_unique` |
| [End](L16/End.lean), [Proof](L16/Proof.lean) | The end of the proof. | `L16.lines16` |

The showcase file [Showcase16_WithProofs.lean](../Showcase16_WithProofs.lean) imports `L16.Proof` and
translates `L16.lines16` into angles.
