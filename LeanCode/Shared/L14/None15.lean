import Shared.L14.N1501
import Shared.L14.N1502
import Shared.L14.N1503
import Shared.L14.N15Cut
import Shared.L14.N15Out
import Shared.L14.CTab
import Lines.NoneEnd
import Shared.L15.More

/-! # No 15 lines at the threshold of 14 lines

The threshold `c0` of 14 lines is smaller than the one of 15 lines, so the hull and the facts `L15.Known` are those of 15 lines. `Shared/L14/N15Cut.lean`: 12 lists of degrees remain;
the search over these leaves 6 triangulations, which have certificates. This makes the case of 14 lines independent of the theorem about 15 lines. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L14.N15
open Tammes Tammes.Hull27 Lines Lines.Gen Lines.Pair Lines.Price
/-- the triangulations that remain -/
def left : List (List (Triple 30)) := (List.range 6).map fun m => full L15.h30 (triQ 30 15 (mapF 15 M m))
theorem codes : (List.range 6).map (mapF 15 M) = Out.certs.map fun c => c.M.F := by decide +kernel
/-- these triangulations have no realization by 15 lines -/
theorem out : ∀ l ∈ left, SOutL L15.h30 c0 l := fun l hl => by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  have k : mapF 15 M m ∈ Out.certs.map fun c => c.M.F := codes ▸ List.mem_map_of_mem hm
  obtain ⟨c, _, e⟩ := List.mem_map.mp k
  rw [← e]
  exact c.out L15.h30 CQ_eq c0_nonneg c0_lt_one tabs_good
theorem goal_left {T : Atlas 30} (g : Goal T) : ∃ l ∈ left, ∃ σ, Comm L15.h30 σ ∧ Shows T σ l := by
  obtain ⟨m, hm, σ, a, b⟩ := g
  exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr hm), σ, a, b⟩
theorem search (X : Fin 15 → V) (T : Atlas 30) (R g : Fin 30 → Fin 30 → ℝ) (s : SepL c0 X) (H : IsHullA (tau L15.h30) T c0 (lift L15.h30 X) R g) (K : L15.Known T) :
    ∃ l ∈ left, ∃ σ, Comm L15.h30 σ ∧ Shows T σ l := by
  have s' := s.lift L15.h30 (by linarith [c0_nonneg])
  obtain ⟨l, m, D⟩ := classes H s' fun v => ⟨(by norm_num : 3 ≤ 4).trans (K.lo v), lt_of_le_of_lt (K.hi v) (by norm_num)⟩
  refine goal_left ?_
  simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N1501.c9 H s' K (D.isClass (by decide))
  · exact N1501.c1 H s' K (D.isClass (by decide))
  · exact N1501.c5 H s' K (D.isClass (by decide))
  · exact N1502.c1 H s' K (D.isClass (by decide))
  · exact N1501.c7 H s' K (D.isClass (by decide))
  · exact N1501.c6 H s' K (D.isClass (by decide))
  · exact N1501.c2 H s' K (D.isClass (by decide))
  · exact N1501.c3 H s' K (D.isClass (by decide))
  · exact N1501.c10 H s' K (D.isClass (by decide))
  · exact N1501.c4 H s' K (D.isClass (by decide))
  · exact N1503.c1 H s' K (D.isClass (by decide))
  · exact N1501.c8 H s' K (D.isClass (by decide))
end L14.N15
/-- **There are no 15 lines with coherence at most the threshold of 14 lines.** -/
theorem L14.no15 : Lines.SNoneL 15 L14.c0 :=
  Lines.SNoneL.of_search L15.c0_nonneg L15.c0_lt_one (by unfold L14.c0 L15.c0; norm_num) L15.none16 L15.known L14.N15.search L14.N15.out
end
#print axioms L14.no15
