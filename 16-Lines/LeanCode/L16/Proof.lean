import L16.End
import L16.Gen

/-! # The best packing of 16 lines: the proof

`L16/Gen.lean`: the search; `L16/COut.lean`: the triangulations that it leaves; `L16/End.lean`: everything else. -/

namespace L16

/-- **The best packing of 16 lines in `ℝ³`** (`L16/Statement.lean`) -/
theorem lines16 : Lines16 := lines16_of_search Gen.search COut.out

end L16
#print axioms L16.lines16
