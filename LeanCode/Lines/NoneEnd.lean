import Lines.MainEnd

/-! # No `n` lines at a threshold `c0` below the optimum: from a small search

The points of `n` lines with coherence at most `c0` have coherence at most `c2` for every `c2 ≥ c0`. So the hull and the facts `P` about the triangulation may be taken at the threshold `c2` of the
case `n` (where `n + 1` lines are already excluded), and all metric estimates (degrees, certificates) at the smaller number `c0`. -/

namespace Lines
open Tammes Hull27

variable {n N : ℕ} {h : N = n + n} {c0 c2 : ℝ}

theorem IsHullA.low {τ : Equiv.Perm (Fin N)} {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c2 Y R g) (hc : c0 ≤ c2) : IsHullA τ T c0 Y R g :=
  { H with R_cos := fun x u e => hc.trans_lt (H.R_cos x u e) }

/-- `n` lines with coherence at most `c0` have a hull for `c2` with the facts `P`; if every such triangulation is in the list `left` and has no realization at `c0`, there are no such lines -/
theorem SNoneL.of_search (h0 : 0 ≤ c2) (h1 : c2 < 1) (hc : c0 ≤ c2) (none : SNoneL (n + 1) c2) {P : Atlas N → Prop} (facts : SFactsL h c2 P) {left : List (List (Triple N))}
    (search : ∀ (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ), SepL c0 X → IsHullA (tau h) T c0 (lift h X) R g → P T → ∃ l ∈ left, ∃ σ, Comm h σ ∧ Shows T σ l)
    (out : ∀ l ∈ left, SOutL h c0 l) : SNoneL n c0 := fun X s => by
  have s2 := s.mono hc
  obtain ⟨T, R, g, H⟩ := exists_hullA.hullL h h0 h1 X s2 (sat_of_no_more_lines h none s2)
  obtain ⟨l, m, σ, q, e⟩ := search X T R g s (H.low hc) (facts X T R g s2 H)
  exact out l m X T R g σ s ((H.low hc).seen q) e

end Lines
#print axioms Lines.SNoneL.of_search
