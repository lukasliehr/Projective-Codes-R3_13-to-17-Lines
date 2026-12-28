import L17.LenK
import L17.SparseL
import L17.Facts
import Lines.GenLen
import Lines.GenExit

/-! # 17 lines: the typed exits of the search are sound -/

noncomputable section
namespace L17.Gen
open Lines Lines.Gen Tammes Tammes.Hull27 Rows.Sparse
theorem debt_ok : Debt N17.pr debt := by
  constructor
  · intro d hd
    interval_cases d <;> (simp only [N17.pr, N17.starFee]; decide)
  · intro r hr
    interval_cases r <;> (simp only [N17.pr, N17.pathFee]; decide)

theorem exits_sound {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} {D : ℕ} {cost : Fin 34 → ℕ} {Goal : Prop} (H : IsHullA (tau h34) T c0 Y R g) (s : Sep c0 Y) (Q : Quo T (tau h34))
    (E t o K H' Z G s' : ℕ) (φ : ℕ → Fin 34) (ok : exits E t o K H' Z G s' = true) (r : Real T (tau h34) D cost 17 K H' Z G s' φ) : Goal :=
  (exitL_sound H s c0_nonneg c0_lt_one c0_two (N17.bounds H s) Q (by norm_num) debt_ok ok r).elim
end L17.Gen
end
#print axioms L17.Gen.exits_sound
