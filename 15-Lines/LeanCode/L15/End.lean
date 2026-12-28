import Shared.L15.Facts
import L15.Rest
import L15.COut
import L15.CEnd

/-! # 15 lines: the theorem from the search

The search leaves the triangulation of the best configuration and those of a list `left`; the certificates of the second kind are `L15/COut.lean`, the way from the first one to the neighbourhood of
the best configuration is `L15/CEnd.lean`. -/

namespace L15
open Tammes Lines Lines.Pair

theorem lines15_of_search {left : List (List (Triple 30))} (search : SSearchL h30 c0 Known (faces :: left)) (out : ∀ l ∈ left, SOutL h30 c0 l) : Lines15 :=
  lines15_of_rest fun _ _ r => ⟨search, out, fun e m => by rw [List.mem_singleton.mp m]; exact CEnd.near r.c_le⟩

end L15
#print axioms L15.lines15_of_search
