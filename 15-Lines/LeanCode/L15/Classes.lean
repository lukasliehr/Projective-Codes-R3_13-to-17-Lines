import L15.P0_6_9_0_0
import L15.P0_7_7_1_0
import L15.P0_8_5_2_0
import L15.P0_8_6_0_1
import L15.P0_9_3_3_0
import L15.P0_9_4_1_1
import L15.P0_10_1_4_0
import L15.P1_4_10_0_0
import L15.P1_5_8_1_0
import L15.P1_6_6_2_0
import L15.P1_6_7_0_1
import L15.P1_7_4_3_0
import L15.P1_7_5_1_1
import L15.P1_8_2_4_0
import L15.P1_9_0_5_0
import L15.P2_2_11_0_0
import L15.P2_3_9_1_0
import L15.P2_4_7_2_0
import L15.P2_4_8_0_1
import L15.P2_5_5_3_0
import L15.P2_5_6_1_1
import L15.P2_6_3_4_0
import L15.P2_7_1_5_0
import L15.P3_0_12_0_0
import L15.P3_1_10_1_0
import L15.P3_2_8_2_0
import L15.P3_2_9_0_1
import L15.P3_3_6_3_0
import L15.P3_3_7_1_1
import L15.P3_4_4_4_0
import L15.P3_5_2_5_0
import L15.P4_0_9_2_0
import L15.P4_0_10_0_1
import L15.P4_1_7_3_0
import L15.P4_2_5_4_0
import L15.Empty0
import L15.Empty1
import L15.PT32
import Shared.L15.More
import Lines.PriceDeg

/-! # The degrees of 15 lines

2 inequalities for the numbers of the lines of degree 4, ..., 8 (`A`: weights, `E`: coefficients of the edges, `H`: charges of the corners) leave 42 of all lists; 7 of these do not occur by the
prices of the stars. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L15
open Tammes Tammes.Hull27 Tammes.Wide Tammes.CertK Lines Lines.Price
variable {τ : Equiv.Perm (Fin 30)} {T : Atlas 30} {Y : Fin 30 → Tammes.V} {R g : Fin 30 → Fin 30 → ℝ}
namespace Cl
def A0 : Nat := 0x26c7e1f8761d8
def E0 : Nat := 0x106f000000000000000000000004a02c150000000000000000004a02c1502c15000000000006c000240002400000000000006c0002400024000000000000
def H0 : Nat := 0x429303424231e4924231e492420e001f420e001f
theorem t0 : tilesOK PT32.T 5 A0 E0 H0 = true := by decide +kernel
def A1 : Nat := 0x2637c1f0741d0
def E1 : Nat := 0x106e000000000000000000000004902815000000000000000000490281502815000000000006c000240002400000000000006c0002400024000000000000
def H1 : Nat := 0x428909474228b9524228b9524205357642053576
theorem t1 : tilesOK PT32.T 5 A1 E1 H1 = true := by decide +kernel
def cuts : List (List Int) := [gains 4 A0 H0 5, gains 4 A1 H1 5]
/-- numbers of the lines of degree 4, ..., 8 -/
def lists : List (List ℕ) := [[0, 6, 9, 0, 0], [0, 7, 7, 1, 0], [0, 8, 5, 2, 0], [0, 8, 6, 0, 1], [0, 9, 3, 3, 0], [0, 9, 4, 1, 1], [0, 10, 1, 4, 0], [1, 4, 10, 0, 0], [1, 5, 8, 1, 0], [1, 6, 6, 2, 0], [1, 6, 7, 0, 1], [1, 7, 4, 3, 0], [1, 7, 5, 1, 1], [1, 8, 2, 4, 0], [1, 9, 0, 5, 0], [2, 2, 11, 0, 0], [2, 3, 9, 1, 0], [2, 4, 7, 2, 0], [2, 4, 8, 0, 1], [2, 5, 5, 3, 0], [2, 5, 6, 1, 1], [2, 6, 3, 4, 0], [2, 7, 1, 5, 0], [3, 0, 12, 0, 0], [3, 1, 10, 1, 0], [3, 2, 8, 2, 0], [3, 2, 9, 0, 1], [3, 3, 6, 3, 0], [3, 3, 7, 1, 1], [3, 4, 4, 4, 0], [3, 5, 2, 5, 0], [4, 0, 9, 2, 0], [4, 0, 10, 0, 1], [4, 1, 7, 3, 0], [4, 2, 5, 4, 0], [0, 10, 2, 2, 1], [0, 11, 0, 3, 1], [1, 8, 3, 2, 1], [2, 6, 4, 2, 1], [4, 1, 8, 1, 1], [4, 3, 3, 5, 0], [5, 0, 6, 4, 0]]
theorem lists_ok : allQ (listOK lists cuts) 5 4 15 (6 * 15 - 6) [] = true := by decide +kernel
theorem cut (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) : ∀ t ∈ cuts, Cut T 4 t := by
  have C {A E H' : ℕ} (ok : tilesOK PT32.T 5 A E H' = true) : Cut T 4 (gains 4 A H' 5) :=
    gains_cut H.toIsHull s c0_lt_one grid32 (small_sound small32) PT32.ok (fun v => by have := degrees H s v; omega) ok
  intro t h
  simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact C t0
  · exact C t1
end Cl

/-- **The degrees of every hull are one of 35 lists.** -/
theorem classes (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    P0_6_9_0_0.cls T ∨ P0_7_7_1_0.cls T ∨ P0_8_5_2_0.cls T ∨ P0_8_6_0_1.cls T ∨ P0_9_3_3_0.cls T ∨ P0_9_4_1_1.cls T ∨ P0_10_1_4_0.cls T ∨ P1_4_10_0_0.cls T ∨ P1_5_8_1_0.cls T ∨ P1_6_6_2_0.cls T ∨ P1_6_7_0_1.cls T ∨ P1_7_4_3_0.cls T ∨ P1_7_5_1_1.cls T ∨ P1_8_2_4_0.cls T ∨ P1_9_0_5_0.cls T ∨ P2_2_11_0_0.cls T ∨ P2_3_9_1_0.cls T ∨ P2_4_7_2_0.cls T ∨ P2_4_8_0_1.cls T ∨ P2_5_5_3_0.cls T ∨ P2_5_6_1_1.cls T ∨ P2_6_3_4_0.cls T ∨ P2_7_1_5_0.cls T ∨ P3_0_12_0_0.cls T ∨ P3_1_10_1_0.cls T ∨ P3_2_8_2_0.cls T ∨ P3_2_9_0_1.cls T ∨ P3_3_6_3_0.cls T ∨ P3_3_7_1_1.cls T ∨ P3_4_4_4_0.cls T ∨ P3_5_2_5_0.cls T ∨ P4_0_9_2_0.cls T ∨ P4_0_10_0_1.cls T ∨ P4_1_7_3_0.cls T ∨ P4_2_5_4_0.cls T := by
  obtain ⟨l, m, D⟩ := cover_cut (n := 15) (lo := 4) (k := 5) rfl H (fun v => by have := degrees H s v; omega) (Cl.cut H s) Cl.lists_ok
  simp only [Cl.lists, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (D.isClass (by decide))
  · exact Or.inr (Or.inl (D.isClass (by decide)))
  · exact Or.inr (Or.inr (Or.inl (D.isClass (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D.isClass (by decide)))))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (D.isClass (by decide)))))))))))))))))))))))))))))))))))
  · exact (P0_10_2_2_1.empty H s (D.isClass (by decide))).elim
  · exact (P0_11_0_3_1.empty H s (D.isClass (by decide))).elim
  · exact (P1_8_3_2_1.empty H s (D.isClass (by decide))).elim
  · exact (P2_6_4_2_1.empty H s (D.isClass (by decide))).elim
  · exact (P4_1_8_1_1.empty H s (D.isClass (by decide))).elim
  · exact (P4_3_3_5_0.empty H s (D.isClass (by decide))).elim
  · exact (P5_0_6_4_0.empty H s (D.isClass (by decide))).elim
end L15
end
#print axioms L15.classes
