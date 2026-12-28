import Lines.GeoAnti
import L16.Base
import L16.Exact

/-! # 16 lines: the main theorem from its parts

`Rest16`: the parts of the proof that are combined here with the hull (Lines/GeoAnti.lean) and the exact configuration (L16/Exact.lean). They are proved in L16/More.lean, L16/Facts.lean,
L16/Gen.lean, L16/COut.lean and L16/CEnd.lean. -/

namespace L16
open Tammes Hull27 Lines
open scoped RealInnerProductSpace

/-- the triangulation of the best configuration: all 60 faces, one half and their antipodes -/
def faces : List (Triple 32) := half ++ half.map fun f => (tau h32 f.2.1, tau h32 f.1, tau h32 f.2.2)

theorem c_le_c0 : c ≤ c0 := by
  have := r5_hi
  refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 c0_nonneg ?_)
  rw [c_sq]
  unfold c0
  nlinarith [sq_nonneg (√5 - 2.23606), r5]

/-- The parts of the proof. `P`: the facts that are known before the search; `left`: the triangulations that the search leaves besides `faces`. -/
structure Rest16 (P : Atlas 32 → Prop) (left : List (List (Triple 32))) : Prop where
  /-- no 17 lines -/
  none : SNoneL 17 c0
  /-- degrees, 3-cycles -/
  facts : SFactsL h32 c0 P
  /-- the search -/
  search : SSearchL h32 c0 P (faces :: left)
  /-- the triangulations that are left have no realization -/
  out : ∀ l ∈ left, SOutL h32 c0 l
  /-- the triangulation of the best configuration has only this realization -/
  fin : SEndL h32 c0 c faces fun Y => CongruentL Y X

/-- **The main theorem from its parts.** -/
theorem Rest16.lines16 {P : Atlas 32 → Prop} {left : List (List (Triple 32))} (H : Rest16 P left) : Lines16 := lines16_of_unique fun _ hY =>
  OpenL.end (h := h32) (c0 := c0) (P := P) (L := faces :: left) (G := fun Y => CongruentL Y X)
    ⟨H.none, exists_hullA.hullL h32 c0_nonneg c0_lt_one, H.facts, H.search, fun l hl => (List.mem_cons.mp hl).elim (fun e => by rw [e]; exact H.fin) fun m => (H.out l m).toEnd c_le_c0 _⟩ c_le_c0 hY

end L16
#print axioms L16.Rest16.lines16
