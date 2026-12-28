import L13.GenL
import L13.Facts
import Lines.SrchMap

/-! # 13 lines: the result of the search

`Goal T`: the triangulation `T` is the one of a best configuration or one of the maps of L13/GenL.lean. `of`: the maps of a batch are in this list. -/

noncomputable section
namespace L13
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
abbrev Goal (T : Atlas 26) : Prop := ∃ F, ((F = GenL.win) ∨ F ∈ GenL.left) ∧ ∃ σ, Comm h26 σ ∧ Shows T σ (full h26 (triQ 26 13 F))
def inL (M k : ℕ) : Bool := (List.range k).all fun m => Nat.beq (mapF 13 M m) GenL.win || GenL.left.any (Nat.beq (mapF 13 M m))
theorem of {M k : ℕ} (e : inL M k = true) (T : Atlas 26) : (∃ m < k, ∃ σ, Comm h26 σ ∧ Shows T σ (full h26 (triQ 26 13 (mapF 13 M m)))) → Goal T := fun ⟨m, hm, σ, a, b⟩ => by
  have := List.all_eq_true.mp e m (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true, List.any_eq_true] at this
  rcases this with e | ⟨F, hF, e⟩
  · exact ⟨_, Or.inl ((Nat.eq_of_beq_eq_true e)), σ, a, b⟩
  · exact ⟨_, Or.inr (Nat.eq_of_beq_eq_true e ▸ hF), σ, a, b⟩
end L13
end
