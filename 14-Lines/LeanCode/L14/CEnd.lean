import L14.CBestRegions
import L14.CBestCover

/-! The tree cover and the finite checks of its terminal regions. -/
namespace L14.CEnd
open Tammes Lines
theorem fin {c : ℝ} (h1 : -1 ≤ c) (cc : c ≤ c0) {X : Fin 14 → V} (r : IsX c X) :
    SEndL h28 c0 c faces (fun Y => CongruentL Y X) :=
  CBestRegions.fin CBestCover.cover h1 cc r
theorem search_fin (c : ℝ) (X : Fin 14 → V) (r : IsX c X) :
    SEndL h28 c0 c faces (fun Y => CongruentL Y X) :=
  CBestRegions.search_fin CBestCover.cover c X r
end L14.CEnd
#print axioms L14.CEnd.fin
