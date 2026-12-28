import L15.End
import L15.Gen

/-! # The best packing of 15 lines: the proof

`L15/Gen.lean`: the search; `L15/COut.lean`: the triangulations that it leaves; `L15/End.lean`: everything else. -/

namespace L15

/-- **The best packing of 15 lines in `ℝ³`** (`L15/Statement.lean`) -/
theorem lines15 : Lines15 := lines15_of_search Gen.search COut.out

end L15
#print axioms L15.lines15
