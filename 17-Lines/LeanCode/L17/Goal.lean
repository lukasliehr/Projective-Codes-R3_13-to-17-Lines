import L17.GenL
import L17.Facts
import Lines.SrchMap

/-! # 17 lines: the result of the search

`Goal T`: the triangulation `T` is the one of a best configuration or one of the maps of L17/GenL.lean. `of`: the maps of a batch are in this list. -/

noncomputable section
namespace L17
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
abbrev Goal (T : Atlas 34) : Prop := ∃ F, ((F = GenL.win0 ∨ F = GenL.win1) ∨ F ∈ GenL.left) ∧ ∃ σ, Comm V0.h34 σ ∧ Shows T σ (full V0.h34 (triQ 34 17 F))
def inL (M k : ℕ) : Bool := (List.range k).all fun m => Nat.beq (mapF 17 M m) GenL.win0 || Nat.beq (mapF 17 M m) GenL.win1 || GenL.left.any (Nat.beq (mapF 17 M m))
theorem of {M k : ℕ} (e : inL M k = true) (T : Atlas 34) : (∃ m < k, ∃ σ, Comm V0.h34 σ ∧ Shows T σ (full V0.h34 (triQ 34 17 (mapF 17 M m)))) → Goal T := fun ⟨m, hm, σ, a, b⟩ => by
  have := List.all_eq_true.mp e m (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true, List.any_eq_true] at this
  rcases this with (e | e) | ⟨F, hF, e⟩
  · exact ⟨_, Or.inl (Or.inl (Nat.eq_of_beq_eq_true e)), σ, a, b⟩
  · exact ⟨_, Or.inl (Or.inr (Nat.eq_of_beq_eq_true e)), σ, a, b⟩
  · exact ⟨_, Or.inr (Nat.eq_of_beq_eq_true e ▸ hF), σ, a, b⟩
end L17
end
