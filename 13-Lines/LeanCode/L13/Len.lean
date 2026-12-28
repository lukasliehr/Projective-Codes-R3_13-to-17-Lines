import L13.LenK
import L13.SparseL
import L13.Facts
import Lines.GenLen
import Lines.GenExit

/-! # 13 lines: the typed exits of the search are sound -/

noncomputable section
namespace L13.Gen
open Lines Lines.Gen Tammes Tammes.Hull27 Rows.Sparse
theorem debt_ok : Debt N13.pr debt := by
  constructor
  · intro d hd
    interval_cases d <;> (simp only [N13.pr, N13.starFee]; decide)
  · intro r hr
    interval_cases r <;> (simp only [N13.pr, N13.pathFee]; decide)

theorem exits_sound {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ} {D : ℕ} {cost : Fin 26 → ℕ} {Goal : Prop} (H : IsHullA (tau h26) T c0 Y R g) (s : Sep c0 Y) (Q : Quo T (tau h26))
    (E t o K H' Z G s' : ℕ) (φ : ℕ → Fin 26) (ok : exits E t o K H' Z G s' = true) (r : Real T (tau h26) D cost 13 K H' Z G s' φ) : Goal :=
  (exitL_sound H s c0_nonneg c0_lt_one c0_two (N13.bounds H s) Q (by norm_num) debt_ok ok r).elim
end L13.Gen
end
#print axioms L13.Gen.exits_sound
