import L16.GenL
import L16.Facts
import Lines.CertPairEnd
import Lines.Price
import Lines.GenCls

/-! # 16 lines: the maps that the search leaves; degree lists -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L16.Gen
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
variable {T : Atlas 32} {Y : Fin 32 → V} {R g : Fin 32 → Fin 32 → ℝ}

theorem counts_of {c dg q : ℕ} {N : List ℕ} (H : IsClass T c dg q)
    (h : ∀ k < 8, 4 ≤ k → (∃ i < c, dgr dg i = k ∧ 2 * cnt q i = N.getD (k - 4) 0) ∨ ((∀ i < c, dgr dg i ≠ k) ∧ N.getD (k - 4) 0 = 0)) : Tammes.Wide.Counts T N := by
  intro k h4 h7
  rcases h k (by omega) h4 with ⟨i, hi, e, n⟩ | ⟨a, n⟩
  · rw [← n, ← e]; exact H.2 i hi
  · rw [n, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ e
    obtain ⟨i, hi, d⟩ := H.1 v
    exact a i hi (by rw [← d, e])

/-- the maps that are left -/
def maps : List ℕ := GenL.win :: GenL.left
abbrev Goal (T : Atlas 32) : Prop := ∃ F ∈ maps, ∃ σ, Comm h32 σ ∧ Shows T σ (full h32 (triQ 32 16 F))
end L16.Gen
end
