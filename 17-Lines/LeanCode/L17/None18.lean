import L17.None18K
import Lines.TripleEnd
import L17.Base

/-! # No 18 lines at the threshold of 17 lines

Three-point bound with sums of squares (`Lines/Triple.lean`, `Lines/TripleEnd.lean`); the certificate is `L17/None18D.lean`,
its evaluation `L17/None18K.lean`. -/

namespace L17
open Lines

/-- **There are no 18 lines with coherence at most `c0`.** -/
theorem none18 : SNoneL 18 c0 := TriK.no_lines None18.data.dec check18 (by rfl) (by norm_num) (by
  show ((20000 : ℕ) : ℝ) * c0 ^ 2 ≤ ((13343 : ℕ) : ℝ); unfold c0; norm_num)

end L17
#print axioms L17.none18
