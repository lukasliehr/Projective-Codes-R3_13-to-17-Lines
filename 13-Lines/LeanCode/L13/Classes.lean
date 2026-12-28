import L13.Cuts
import L13.Empty0

/-! # The degrees of 13 lines, the case split -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L13
open Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines Lines.Price
variable {τ : Equiv.Perm (Fin 26)} {T : Atlas 26} {Y : Fin 26 → Tammes.V} {R g : Fin 26 → Fin 26 → ℝ}

/-- **The degrees of every hull are one of 144 lists.** -/
theorem classes (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) : ∃ l ∈ Cl.keep, Deg T 3 l := by
  obtain ⟨l, m, D⟩ := cover_fast (n := 13) (lo := 3) (k := 7) rfl H (fun v => by have := degrees H s v; omega) (Cl.cut H s) Cl.lists_ok
  rcases List.mem_append.mp m with m | m
  · exact ⟨l, m, D⟩
  simp only [Cl.none, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact (P0_1_9_0_2_0_1.empty H s (D.isClass (by decide))).elim
  · exact (P2_0_5_2_3_1_0.empty H s (D.isClass (by decide))).elim
end L13
end
#print axioms L13.classes
