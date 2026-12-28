import Tammes.DegMix
import Tammes.StarSum
import Tammes.GeoClique3
import Tammes.Main
import Tammes.DegCls

/-! # A vertex of degree 3

`order3`: its three neighbours in the order of their degrees. -/

noncomputable section
namespace Tammes.LinkData
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem order3 {Z : Fin N} (h3 : (T.nbr Z).card = 3) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr Z = {A, B, C} ∧ (T.nbr A).card ≤ (T.nbr B).card ∧ (T.nbr B).card ≤ (T.nbr C).card := by
  classical
  obtain ⟨A, B, C, ab, ac, bc, hn⟩ := card_eq_three.mp h3
  have ord : ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr Z = {A, B, C} ∧ (T.nbr A).card ≤ (T.nbr B).card ∧ (T.nbr B).card ≤ (T.nbr C).card := by
    have p1 : ({A, B, C} : Finset (Fin N)) = {A, C, B} := by ext; simp; tauto
    have p2 : ({A, B, C} : Finset (Fin N)) = {B, A, C} := by ext; simp; tauto
    have p3 : ({A, B, C} : Finset (Fin N)) = {B, C, A} := by ext; simp; tauto
    have p4 : ({A, B, C} : Finset (Fin N)) = {C, A, B} := by ext; simp; tauto
    have p5 : ({A, B, C} : Finset (Fin N)) = {C, B, A} := by ext; simp; tauto
    rcases le_total (T.nbr A).card (T.nbr B).card with q1 | q1 <;> rcases le_total (T.nbr B).card (T.nbr C).card with q2 | q2 <;> rcases le_total (T.nbr A).card (T.nbr C).card with q3 | q3
    · exact ⟨A, B, C, ab, ac, bc, hn, q1, q2⟩
    · exact ⟨A, B, C, ab, ac, bc, hn, q1, q2⟩
    · exact ⟨A, C, B, ac, ab, bc.symm, hn.trans p1, q3, q2⟩
    · exact ⟨C, A, B, ac.symm, bc.symm, ab, hn.trans p4, q3, q1⟩
    · exact ⟨B, A, C, ab.symm, bc, ac, hn.trans p2, q1, q3⟩
    · exact ⟨B, C, A, bc, ab.symm, ac.symm, hn.trans p3, q2, q3⟩
    · exact ⟨C, B, A, bc.symm, ac.symm, ab.symm, hn.trans p5, q2, q1⟩
    · exact ⟨C, B, A, bc.symm, ac.symm, ab.symm, hn.trans p5, q2, q1⟩
  exact ord

end Tammes.LinkData
