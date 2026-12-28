import Lines.MainEnd
import Lines.Main
import Shared.L15.Base
import Lines.Model
import Lines.LocRef
import Shared.L15.Map
import Lines.LocK
import Tammes.LocParts
import Tammes.LocInst
import Shared.L15.More
import Shared.L15.Fours
import Shared.L15.Diamond
import Lines.DegWord

/-! # 15 lines: the facts before the search

`Known T`: all degrees are between 4 and 8, and every closed path of three edges is a face.
A vertex of degree 4, 5, 6 has at most 1, 2, 3 neighbours of degree 4, and the four corners of two faces with a common edge have degrees with the sum at least 19. -/

namespace L15
open Tammes Hull27 Lines

/-- what is known about the triangulation before the search -/
structure Known (T : Atlas 30) : Prop where
  lo : ∀ v, 4 ≤ (T.nbr v).card
  hi : ∀ v, (T.nbr v).card ≤ 8
  clique : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x
  four : ∀ v, ((T.nbr v).filter fun u => (T.nbr u).card = 4).card ≤ Lines.Fours.cap (T.nbr v).card
  two : ∀ {v a b c}, T.Tri v a b → T.Tri v b c → 4 ≤ (T.nbr v).card → 4 ≤ (T.nbr a).card → 4 ≤ (T.nbr b).card → 4 ≤ (T.nbr c).card →
    19 ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card

theorem known : SFactsL h30 c0 Known := fun X T R g hX H =>
  have s := hX.lift h30 (by linarith [c0_nonneg])
  ⟨fun v => (degrees H s v).1, fun v => (degrees H s v).2, clique H s, Fours.neighbours H s, fun t u => Diamond.sum19 H s t u⟩

/-- for the test `Lines.Word.bad`: which stars do not occur -/
theorem Known.stars {T : Atlas 30} (K : Known T) : StarFacts T [] Lines.Fours.cap 19 := ⟨fun z h => absurd (K.lo z) (by omega), K.four, K.two⟩

end L15
