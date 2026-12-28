import Lines.MainEnd
import Lines.Main
import Shared.L14.Base
import Tammes.Ref
import Lines.LocRef
import Shared.L14.Map
import Lines.LocK
import Tammes.LocParts
import Tammes.LocInst
import Lines.Model
import Shared.L14.More
import Shared.L14.Fours
import Shared.L14.Diamond
import Lines.DegWord

/-! # 14 lines: the facts before the search

`Known T`: all degrees are between 3 and 9; the neighbours of a vertex of degree 3 have one of the triples `tips` of degrees; a closed path of three edges is a face or runs around a vertex of
degree 3.
A vertex of degree 4, 5, 6 has at most 1, 2, 3 neighbours of degree 4, and the four corners of two faces with a common edge have degrees with the sum at least 19. -/

namespace L14
open Tammes Hull27 Lines

/-- what is known about the triangulation before the search -/
structure Known (T : Atlas 28) : Prop where
  lo : ∀ v, 3 ≤ (T.nbr v).card
  hi : ∀ v, (T.nbr v).card ≤ 9
  tip : ∀ z, (T.nbr z).card = 3 → ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr z = {A, B, C} ∧ ((T.nbr A).card, (T.nbr B).card, (T.nbr C).card) ∈ tips
  clique3 : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x ∨ (∃ w, IsHull.Link3 T x u y w) ∨ ∃ w, IsHull.Link3 T y u x w
  four : ∀ v, ((T.nbr v).filter fun u => (T.nbr u).card = 4).card ≤ Lines.Fours.cap (T.nbr v).card
  two : ∀ {v a b c}, T.Tri v a b → T.Tri v b c → 4 ≤ (T.nbr v).card → 4 ≤ (T.nbr a).card → 4 ≤ (T.nbr b).card → 4 ≤ (T.nbr c).card →
    19 ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card

theorem known : SFactsL h28 c0 Known := fun X T R g hX H =>
  have s := hX.lift h28 (by linarith [c0_nonneg])
  ⟨fun v => (degrees H s v).1, fun v => (degrees H s v).2, fun _ => tip H s, clique3 H.toIsHull s, Fours.neighbours H s, fun t u => Diamond.sum19 H s t u⟩

/-- for the test `Lines.Word.bad`: which stars do not occur -/
theorem Known.stars {T : Atlas 28} (K : Known T) : StarFacts T tips Lines.Fours.cap 19 := ⟨K.tip, K.four, K.two⟩

end L14
