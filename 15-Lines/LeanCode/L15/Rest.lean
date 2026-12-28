import Shared.L15.Facts
import L15.Main
import Shared.L15.More
import Shared.L15.Fours
import Shared.L15.Diamond
import Lines.DegWord

/-! # 15 lines: the theorem from the search and the certificates -/

namespace L15
open Tammes Hull27 Lines

/-- the theorem from the search and the certificates -/
theorem lines15_of_rest {left : List (List (Triple 30))} (H : ∀ (c : ℝ) (X : Fin 15 → V), IsX c X → Parts Known left c) : Lines15 := lines15_of_parts none16 known H

end L15
#print axioms L15.lines15_of_rest
