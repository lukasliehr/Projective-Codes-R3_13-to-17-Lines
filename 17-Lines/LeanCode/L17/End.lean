import L17.Main
import L17.Facts
import L17.None18

/-! # 17 lines: the theorem from the search and the certificates

The search leaves the two triangulations of the best configuration, `ends = [V0.faces, V1.faces]`, and those of a list `left`. `fin0`, `fin1`: the first two lead to the best configuration.
The search uses the threshold `c0`, the certificates the smaller one `c1`. -/

namespace L17
open Tammes Lines

theorem lines17_of_search {left : List (List (Triple 34))} (search : SSearchL V0.h34 c0 Known (V0.faces :: V1.faces :: left)) (out : ∀ l ∈ left, SOutL V0.h34 c1 l)
    (fin0 : ∀ (c : ℝ) (X : Fin 17 → V), IsX c X → SEndL V0.h34 c1 c V0.faces fun Y => CongruentL Y X)
    (fin1 : ∀ (c : ℝ) (X : Fin 17 → V), IsX c X → SEndL V0.h34 c1 c V1.faces fun Y => CongruentL Y X) : Lines17 :=
  lines17_of_parts none18 known fun c X r => ⟨search, out, fun l m => by
    rcases List.mem_pair.mp m with rfl | rfl
    · exact fin0 c X r
    · exact fin1 c X r⟩

end L17
#print axioms L17.lines17_of_search
