import L17.End
import L17.Gen
import L17.COut
import L17.CEnd0
import L17.CEnd1

/-! # The best packing of 17 lines: the proof

`L17/Gen.lean`: the search; `L17/COut.lean`: the triangulations that it leaves; `L17/CEnd0.lean`, `L17/CEnd1.lean`: the two triangulations of the best configuration; `L17/End.lean`: everything else. -/

namespace L17

/-- **The best packing of 17 lines in `ℝ³`** (`L17/Statement.lean`) -/
theorem lines17 : Lines17 := lines17_of_search Gen.search COut.out fin0 fin1

end L17
#print axioms L17.lines17
