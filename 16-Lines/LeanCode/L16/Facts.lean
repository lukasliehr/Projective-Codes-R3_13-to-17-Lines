import L16.More
import L16.Ess
import L16.Loc
import L16.Main

/-! # 16 lines: the facts before the search

`Known T`: all degrees are between 4 and 7, every 3-cycle of edges is a face, and no path of three edges connects antipodal vertices. `Rest`: the three other parts of the proof: the search,
the certificates of the triangulations that are left, and the way from the triangulation of the best configuration to its neighbourhood. -/

namespace L16
open Tammes Hull27 Lines

/-- what is known about the triangulation before the search -/
structure Known (T : Atlas 32) : Prop where
  lo : ∀ v, 4 ≤ (T.nbr v).card
  hi : ∀ v, (T.nbr v).card ≤ 7
  clique : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x
  path3 : ∀ x a b, T.edge x a → T.edge a b → ¬ T.edge b (tau h32 x)

theorem known : SFactsL h32 c0 Known := fun X T R g hX H =>
  have s := hX.lift h32 (by linarith [c0_nonneg])
  ⟨fun v => (degrees H s v).1, fun v => (degrees H s v).2, clique H.toIsHull s, fun _ _ _ a b => no_path3 H s a b⟩

/-- the other parts of the proof -/
structure Rest (left : List (List (Triple 32))) : Prop where
  search : SSearchL h32 c0 Known (faces :: left)
  out : ∀ l ∈ left, SOutL h32 c0 l
  near : SNearsL h32 c0 c edges faces [prod] (33/1000)

theorem Rest.lines16 {left : List (List (Triple 32))} (H : Rest left) : Lines16 :=
  Rest16.lines16 ⟨none17, known, H.search, H.out, SNearsL.toEnd (by linarith [c_pos]) H.near fun p m => by rw [List.mem_singleton.mp m]; exact local_unique⟩

end L16
#print axioms L16.Rest.lines16
