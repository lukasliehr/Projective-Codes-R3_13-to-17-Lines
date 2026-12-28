import Lines.Main
import Lines.GeoAnti

/-! # The end of a proof for `n` lines

`unique_of_parts`: the theorem of a case from its parts. `ends`: the triangulations of the best configuration (more than one if its hull has faces that are not triangles) with their edges;
`left`: the other triangulations that the search leaves. -/

namespace Lines
open Tammes Hull27
open scoped RealInnerProductSpace

variable {n N : ℕ}

/-- the parts of a proof for `n` lines, after the facts `P` about the triangulation have been proved -/
structure PartsL (h : N = n + n) (c0 c : ℝ) (P : Atlas N → Prop) (ends : List (List (Fin N × Fin N) × List (Triple N))) (left : List (List (Triple N))) (ps : List (Fin N → Fin N → ℝ))
    (del : ℝ) : Prop where
  search : SSearchL h c0 P (ends.map Prod.snd ++ left)
  out : ∀ l ∈ left, SOutL h c0 l
  near : ∀ e ∈ ends, SNearsL h c0 c e.1 e.2 ps del

/-- **Uniqueness from the parts.** -/
theorem PartsL.unique {h : N = n + n} {c0 c : ℝ} {P : Atlas N → Prop} {ends : List (List (Fin N × Fin N) × List (Triple N))} {left : List (List (Triple N))} {ps : List (Fin N → Fin N → ℝ)}
    {del : ℝ} (H : PartsL h c0 c P ends left ps del) (h1 : c0 < 1) (h0 : 0 ≤ c) (hc : c ≤ c0) (none : SNoneL (n + 1) c0) (facts : SFactsL h c0 P) {X : Fin n → V}
    (uniq : ∀ e ∈ ends, ∀ p ∈ ps, SUniqueL h c X e.1 e.2 p del) (Y : Fin n → V) (hY : SepL c Y) : CongruentL Y X := by
  refine OpenL.end (h := h) (c0 := c0) (P := P) (L := ends.map Prod.snd ++ left) (G := fun Y => CongruentL Y X)
    ⟨none, exists_hullA.hullL h (h0.trans hc) h1, facts, H.search, fun l hl => ?_⟩ hc hY
  rcases List.mem_append.mp hl with m | m
  · obtain ⟨e, me, rfl⟩ := List.mem_map.mp m
    exact SNearsL.toEnd (by linarith) (H.near e me) (uniq e me)
  · exact (H.out l m).toEnd hc _

end Lines
#print axioms Lines.PartsL.unique
