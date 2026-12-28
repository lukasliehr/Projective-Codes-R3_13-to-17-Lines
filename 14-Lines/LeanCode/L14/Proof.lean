import L14.End
import L14.Gen
import L14.COut
import L14.CEnd

/-! # The best packing of 14 lines: the proof

`L14/Gen.lean`: the search; `L14/COut.lean`: the triangulations that it leaves; `L14/CEnd.lean`: the triangulation of the best configuration; `L14/End.lean`: everything else. -/

namespace L14

/-- **The best packing of 14 lines in `ℝ³`** (`L14/Statement.lean`) -/
theorem lines14 : Lines14 := lines14_of_search Gen.search COut.out fun _ _ r => CEnd.fin (by linarith [r.c_nonneg]) r.c_le r

end L14
#print axioms L14.lines14
