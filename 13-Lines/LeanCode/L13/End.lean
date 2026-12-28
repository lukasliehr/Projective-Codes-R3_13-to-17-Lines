import L13.Facts
import L13.CEnd
import L13.None14

/-! # 13 lines: the theorem from the search and the certificates

That there are no 14 lines with coherence at most `c0` is `L13/None14.lean`. The search leaves the triangulation of the best configuration and those of a list `left`; the way from the first one to the neighbourhood
of the best configuration is `L13/CEnd.lean`. -/

namespace L13
open Tammes Lines Lines.Pair

theorem lines13_of_search {left : List (List (Triple 26))} (search : SSearchL h26 c0 Known (faces :: left)) (out : ∀ l ∈ left, SOutL h26 c0 l) : Lines13 :=
  lines13_of_parts no14 known fun _ _ r => ⟨search, out, fun e m => by rw [List.mem_singleton.mp m]; exact CEnd.near r.c_le⟩

end L13
#print axioms L13.lines13_of_search
