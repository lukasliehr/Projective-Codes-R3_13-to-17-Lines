import L16.P0_10_2_4
import L16.P0_6_10_0
import L16.P0_7_8_1
import L16.P0_8_6_2
import L16.P0_9_4_3
import L16.P1_4_11_0
import L16.P1_5_9_1
import L16.P1_6_7_2
import L16.P1_7_5_3
import L16.P2_2_12_0
import L16.P2_3_10_1
import L16.P2_4_8_2
import L16.P2_5_6_3
import L16.P3_0_13_0
import L16.P3_1_11_1
import L16.P3_2_9_2
import L16.Empty0
import L16.Empty1
import L16.Empty2
import L16.Empty3
import Lines.PriceCls

/-! # The degrees of 16 lines

40 lists of numbers of lines of degree 4, ..., 7 satisfy the formula of Euler, 24 of them do not occur. -/

noncomputable section
namespace L16
open Tammes Tammes.Hull27 Tammes.Wide Lines Lines.Price
variable {τ : Equiv.Perm (Fin 32)} {T : Atlas 32} {Y : Fin 32 → Tammes.V} {R g : Fin 32 → Fin 32 → ℝ}
def lists : List (List ℕ) := [[0, 6, 10, 0], [0, 7, 8, 1], [0, 8, 6, 2], [0, 9, 4, 3], [0, 10, 2, 4], [0, 11, 0, 5], [1, 4, 11, 0], [1, 5, 9, 1], [1, 6, 7, 2], [1, 7, 5, 3], [1, 8, 3, 4], [1, 9, 1, 5], [2, 2, 12, 0], [2, 3, 10, 1], [2, 4, 8, 2], [2, 5, 6, 3], [2, 6, 4, 4], [2, 7, 2, 5], [2, 8, 0, 6], [3, 0, 13, 0], [3, 1, 11, 1], [3, 2, 9, 2], [3, 3, 7, 3], [3, 4, 5, 4], [3, 5, 3, 5], [3, 6, 1, 6], [4, 0, 10, 2], [4, 1, 8, 3], [4, 2, 6, 4], [4, 3, 4, 5], [4, 4, 2, 6], [4, 5, 0, 7], [5, 0, 7, 4], [5, 1, 5, 5], [5, 2, 3, 6], [5, 3, 1, 7], [6, 0, 4, 6], [6, 1, 2, 7], [6, 2, 0, 8], [7, 0, 1, 8]]
theorem lists_ok : allQ (fun l => decide (l ∈ lists)) 4 4 16 (6 * 16 - 6) [] = true := by decide +kernel

/-- **The degrees of every hull are one of 16 lists.** -/
theorem classes (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    P0_10_2_4.cls T ∨ P0_6_10_0.cls T ∨ P0_7_8_1.cls T ∨ P0_8_6_2.cls T ∨ P0_9_4_3.cls T ∨ P1_4_11_0.cls T ∨ P1_5_9_1.cls T ∨ P1_6_7_2.cls T ∨ P1_7_5_3.cls T ∨ P2_2_12_0.cls T ∨ P2_3_10_1.cls T ∨ P2_4_8_2.cls T ∨ P2_5_6_3.cls T ∨ P3_0_13_0.cls T ∨ P3_1_11_1.cls T ∨ P3_2_9_2.cls T := by
  obtain ⟨l, m, D⟩ := cover (n := 16) (lo := 4) (k := 4) rfl H (fun v => by have := degrees H s v; omega) lists_ok
  simp only [lists, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (D.isClass (by decide)))
  · exact Or.inr (Or.inr (Or.inl (D.isClass (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))
  · exact Or.inl (D.isClass (by decide))
  · exact (P0_11_0_5.empty H s (D.isClass (by decide))).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))
  · exact (P1_8_3_4.empty H s (D.isClass (by decide))).elim
  · exact (P1_9_1_5.empty H s (D.isClass (by decide))).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))
  · exact (P2_6_4_4.empty H s (D.isClass (by decide))).elim
  · exact (P2_7_2_5.empty H s (D.isClass (by decide))).elim
  · exact (P2_8_0_6.empty H s (D.isClass (by decide))).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (D.isClass (by decide))))))))))))))))
  · exact (P3_3_7_3.empty H s (D.isClass (by decide))).elim
  · exact (P3_4_5_4.empty H s (D.isClass (by decide))).elim
  · exact (P3_5_3_5.empty H s (D.isClass (by decide))).elim
  · exact (P3_6_1_6.empty H s (D.isClass (by decide))).elim
  · exact (P4_0_10_2.empty H s (D.isClass (by decide))).elim
  · exact (P4_1_8_3.empty H s (D.isClass (by decide))).elim
  · exact (P4_2_6_4.empty H s (D.isClass (by decide))).elim
  · exact (P4_3_4_5.empty H s (D.isClass (by decide))).elim
  · exact (P4_4_2_6.empty H s (D.isClass (by decide))).elim
  · exact (P4_5_0_7.empty H s (D.isClass (by decide))).elim
  · exact (P5_0_7_4.empty H s (D.isClass (by decide))).elim
  · exact (P5_1_5_5.empty H s (D.isClass (by decide))).elim
  · exact (P5_2_3_6.empty H s (D.isClass (by decide))).elim
  · exact (P5_3_1_7.empty H s (D.isClass (by decide))).elim
  · exact (P6_0_4_6.empty H s (D.isClass (by decide))).elim
  · exact (P6_1_2_7.empty H s (D.isClass (by decide))).elim
  · exact (P6_2_0_8.empty H s (D.isClass (by decide))).elim
  · exact (P7_0_1_8.empty H s (D.isClass (by decide))).elim
end L16
end
#print axioms L16.classes
