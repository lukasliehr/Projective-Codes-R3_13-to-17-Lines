import L17.Cuts
import L17.Empty0
import L17.Empty1
import L17.Empty2
import L17.Empty3
import L17.Empty4
import L17.Empty5

/-! # The degrees of 17 lines, the case split -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L17
open Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines Lines.Price
variable {τ : Equiv.Perm (Fin 34)} {T : Atlas 34} {Y : Fin 34 → Tammes.V} {R g : Fin 34 → Fin 34 → ℝ}

/-- **The degrees of every hull are one of 258 lists.** -/
theorem classes (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) : ∃ l ∈ Cl.keep, Deg T 3 l := by
  obtain ⟨l, m, D⟩ := cover_fast (n := 17) (lo := 3) (k := 7) rfl H (fun v => by have := degrees H s v; omega) (Cl.cut H s) Cl.lists_ok
  rcases List.mem_append.mp m with m | m
  · exact ⟨l, m, D⟩
  simp only [Cl.none, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (P1_1_7_4_3_0_1.empty H s (D.isClass (by decide))).elim
  · exact (P1_3_5_1_6_1_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_0_12_2_1_1_1.empty H s (D.isClass (by decide))).elim
  · exact (P0_2_7_6_0_1_1.empty H s (D.isClass (by decide))).elim
  · exact (P0_2_9_2_1_3_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_3_7_3_1_3_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_4_5_4_1_3_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_5_4_2_4_2_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_2_10_0_2_3_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_4_4_6_0_3_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_5_2_7_0_3_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_6_0_8_0_3_0.empty H s (D.isClass (by decide))).elim
end L17
end
#print axioms L17.classes
