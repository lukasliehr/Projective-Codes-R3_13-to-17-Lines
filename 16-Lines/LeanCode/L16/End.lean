import L16.Facts
import L16.COut
import L16.CEnd

/-! # 16 lines: the theorem from the search

The search leaves the triangulation of the best configuration and those of a list `left`; the certificates of the second kind are `L16/COut.lean`, the way from the first one to the neighbourhood of
the best configuration is `L16/CEnd.lean`. -/

namespace L16
open Tammes Lines Lines.Pair

theorem lines16_of_search {left : List (List (Triple 32))} (search : SSearchL h32 c0 Known (faces :: left)) (out : ∀ l ∈ left, SOutL h32 c0 l) : Lines16 :=
  Rest.lines16 ⟨search, out, CEnd.near⟩

end L16
#print axioms L16.lines16_of_search
