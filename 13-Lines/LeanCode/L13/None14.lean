import L13.N1401
import L13.N1402
import L13.N1403
import L13.N14Cut
import L13.N14Out
import L13.CTab
import Lines.NoneEnd
import Shared.L14.None15

/-! # No 14 lines at the threshold of 13 lines

The threshold `c0` of 13 lines is smaller than the one of 14 lines, so the hull and the facts `L14.Known` are those of 14 lines. `L13/N14Cut.lean`: 19 lists of degrees remain;
the search over these leaves 7 triangulations, which have certificates. This makes the case of 13 lines independent of the theorem about 14 lines. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L13.N14
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the triangulations that remain -/
def left : List (List (Triple 28)) := (List.range 7).map fun m => full L14.h28 (triQ 28 14 (mapF 14 M m))
theorem codes : (List.range 7).map (mapF 14 M) = Out.certs.map fun c => c.M.F := by decide +kernel
/-- these triangulations have no realization by 14 lines -/
theorem out : ∀ l ∈ left, SOutL L14.h28 c0 l := fun l hl => by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  have k : mapF 14 M m ∈ Out.certs.map fun c => c.M.F := codes ▸ List.mem_map_of_mem hm
  obtain ⟨c, _, e⟩ := List.mem_map.mp k
  rw [← e]
  exact c.out L14.h28 CQ_eq c0_nonneg c0_lt_one tabs_good
theorem goal_left {T : Atlas 28} (g : Goal T) : ∃ l ∈ left, ∃ σ, Comm L14.h28 σ ∧ Shows T σ l := by
  obtain ⟨m, hm, σ, a, b⟩ := g
  exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr hm), σ, a, b⟩
theorem search (X : Fin 14 → V) (T : Atlas 28) (R g : Fin 28 → Fin 28 → ℝ) (s : SepL c0 X) (H : IsHullA (tau L14.h28) T c0 (lift L14.h28 X) R g) (K : L14.Known T) :
    ∃ l ∈ left, ∃ σ, Comm L14.h28 σ ∧ Shows T σ l := by
  have s' := s.lift L14.h28 (by linarith [c0_nonneg])
  obtain ⟨l, m, D⟩ := classes H s' fun v => ⟨(by norm_num : 3 ≤ 3).trans (K.lo v), lt_of_le_of_lt (K.hi v) (by norm_num)⟩
  refine goal_left ?_
  simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N1402.c4 H s' K (D.isClass (by decide))
  · exact N1401.c1 H s' K (D.isClass (by decide))
  · exact N1401.c14 H s' K (D.isClass (by decide))
  · exact N1401.c3 H s' K (D.isClass (by decide))
  · exact N1402.c2 H s' K (D.isClass (by decide))
  · exact N1403.c1 H s' K (D.isClass (by decide))
  · exact N1402.c1 H s' K (D.isClass (by decide))
  · exact N1401.c13 H s' K (D.isClass (by decide))
  · exact N1401.c4 H s' K (D.isClass (by decide))
  · exact N1401.c5 H s' K (D.isClass (by decide))
  · exact N1401.c9 H s' K (D.isClass (by decide))
  · exact N1402.c3 H s' K (D.isClass (by decide))
  · exact N1401.c8 H s' K (D.isClass (by decide))
  · exact N1401.c11 H s' K (D.isClass (by decide))
  · exact N1401.c7 H s' K (D.isClass (by decide))
  · exact N1401.c2 H s' K (D.isClass (by decide))
  · exact N1401.c12 H s' K (D.isClass (by decide))
  · exact N1401.c6 H s' K (D.isClass (by decide))
  · exact N1401.c10 H s' K (D.isClass (by decide))
end L13.N14
/-- **There are no 14 lines with coherence at most the threshold of 13 lines.** -/
theorem L13.no14 : Lines.SNoneL 14 L13.c0 :=
  Lines.SNoneL.of_search L14.c0_nonneg L14.c0_lt_one (by unfold L13.c0 L14.c0; norm_num) L14.no15 L14.known L13.N14.search L13.N14.out
end
#print axioms L13.no14
