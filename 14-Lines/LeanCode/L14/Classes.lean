import L14.Cuts
import L14.Empty0
import L14.Empty1
import L14.Empty2
import L14.Empty3
import L14.Empty4
import L14.Empty5
import L14.Empty6
import L14.Empty7
import L14.Empty8
import L14.Empty9
import L14.Empty10
import L14.Empty11
import L14.Empty12

/-! # The degrees of 14 lines, the case split -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L14
open Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines Lines.Price
variable {τ : Equiv.Perm (Fin 28)} {T : Atlas 28} {Y : Fin 28 → Tammes.V} {R g : Fin 28 → Fin 28 → ℝ}

/-- **The degrees of every hull are one of 110 lists.** -/
theorem classes (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) : ∃ l ∈ Cl.keep, Deg T 3 l := by
  obtain ⟨l, m, D⟩ := cover_fast (n := 14) (lo := 3) (k := 7) rfl H (fun v => by have := degrees H s v; omega) (Cl.cut H s) Cl.lists_ok
  rcases List.mem_append.mp m with m | m
  · exact ⟨l, m, D⟩
  simp only [Cl.none, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (P2_1_1_8_1_1_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_1_8_3_1_0_1.empty H s (D.isClass (by decide))).elim
  · exact (P0_2_6_4_1_0_1.empty H s (D.isClass (by decide))).elim
  · exact (P0_3_6_1_2_2_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_4_3_4_1_2_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_5_1_5_1_2_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_0_7_3_2_1_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_0_8_1_3_1_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_0_8_2_1_2_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_1_5_3_4_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_1_7_0_4_1_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_2_2_6_3_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_2_3_4_4_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_2_3_6_0_2_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_2_4_2_5_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_3_1_5_4_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_3_1_7_0_2_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_3_3_1_6_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_4_0_5_3_1_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_4_1_2_6_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P2_0_3_7_1_1_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_2_8_0_2_2_0.empty H s (D.isClass (by decide))).elim
  · exact (P0_6_0_3_4_1_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_0_7_2_4_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_0_7_4_0_2_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_2_5_0_6_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P1_4_0_4_5_0_0.empty H s (D.isClass (by decide))).elim
  · exact (P2_0_3_6_3_0_0.empty H s (D.isClass (by decide))).elim
end L14
end
#print axioms L14.classes
