import L17.ForbidK
import L17.BTc16x16
import L17.SparseL
import Lines.ForbidCase

/-! # Small forbidden maps for 17 lines

`part`: a list of rows that passes the test excludes its small maps. -/

noncomputable section
namespace L17.Fb
open Lines Lines.Forbid Tammes Hull27

theorem pr_eq : pr = Rows.Sparse.N17.pr := by
  have e (k a x y : ℕ) : (bif Nat.beq k a then x else y) = if k = a then x else y := by
    by_cases h : k = a
    · rw [if_pos h, Nat.beq_eq.mpr h]; rfl
    · rw [if_neg h, show Nat.beq k a = false by rw [Bool.eq_false_iff]; exact fun j => h (Nat.beq_eq.mp j)]; rfl
  have s : starFee = Rows.Sparse.N17.starFee := by funext k; unfold starFee Rows.Sparse.N17.starFee; simp only [e]
  have p : pathFee = Rows.Sparse.N17.pathFee := by funext k; unfold pathFee Rows.Sparse.N17.pathFee; simp only [e]
  unfold pr Rows.Sparse.N17.pr; rw [s, p]

theorem case : Case (8167897 / 10000000) 34 L17.LBc16x16.L pr 36103 144894 where
  good := ⟨_, _, _, L17.BTc16x16.good⟩
  lo := tileOK_sound (by norm_num) L17.BTc16x16.good (by decide +kernel)
  hi := tileOK_sound (by norm_num) L17.BTc16x16.good (by decide +kernel)
  c0 := by norm_num
  c1 := by norm_num
  c2 := by norm_num
  len H sep := by rw [pr_eq]; exact Rows.Sparse.N17.bounds H sep

theorem part {τ : Equiv.Perm (Fin 34)} {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA τ T (8167897 / 10000000) Y R g) (sep : Sep (8167897 / 10000000) Y) {ds : List (ℕ × ℕ)}
    (C : Cls T ds) {es : List Com} (co : es.all (com ds) = true) {PT j : ℕ} {Ws : List ℕ} (ok : rows ds es PT j Ws = true) : Part T τ PT j (j + Ws.length) :=
  rows_sound case H sep C co ok
end L17.Fb
end
#print axioms L17.Fb.part
