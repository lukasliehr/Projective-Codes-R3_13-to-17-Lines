import Shared.L14.Facts
import Shared.L14.None15
import L14.Main
import L14.Stars

/-! # 14 lines: the theorem from the search and the certificates

The search leaves the triangulation of the best configuration and those of a list `left`. `fin`: the first one leads to the best configuration. That there are no 15 lines at the threshold is
`Shared/L14/None15.lean`. -/

namespace L14
open Tammes Lines

theorem lines14_of_search {left : List (List (Triple 28))} (search : SSearchL h28 c0 Known (faces :: left)) (out : ∀ l ∈ left, SOutL h28 c0 l)
    (fin : ∀ (c : ℝ) (X : Fin 14 → V), IsX c X → SEndL h28 c0 c faces fun Y => CongruentL Y X) : Lines14 :=
  lines14_of_parts no15 known fun c X r => ⟨search, out, fun l m => by rw [List.mem_singleton.mp m]; exact fin c X r⟩

end L14
#print axioms L14.lines14_of_search
