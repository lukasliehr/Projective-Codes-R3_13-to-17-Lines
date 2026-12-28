import L13.End
import L13.Gen
import L13.COut

/-! # The best packing of 13 lines: the proof

`L13/Gen.lean`: the search; `L13/COut.lean`: the triangulations that it leaves; `L13/End.lean`: everything else. -/

namespace L13

/-- **The best packing of 13 lines in `ℝ³`** (`L13/Statement.lean`) -/
theorem lines13 : Lines13 := lines13_of_search Gen.search COut.out

end L13
#print axioms L13.lines13
