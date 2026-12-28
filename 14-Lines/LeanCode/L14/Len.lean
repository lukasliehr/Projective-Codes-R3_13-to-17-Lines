import Shared.L14.LenK
import Shared.L14.SparseL
import L14.SparseLSound
import Shared.L14.Facts
import Lines.GenLen
import Lines.GenExit
import L14.Main

/-! # 14 lines: the typed exits of the search are sound -/

noncomputable section
namespace L14.Gen
open Lines Lines.Gen Tammes Tammes.Hull27 Rows.Sparse
theorem debt_ok : Debt N14.pr debt := by
  constructor
  · intro d hd
    interval_cases d <;> (simp only [N14.pr, N14.starFee]; decide)
  · intro r hr
    interval_cases r <;> (simp only [N14.pr, N14.pathFee]; decide)

theorem exits_sound {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ} {D : ℕ} {cost : Fin 28 → ℕ} {Goal : Prop} (H : IsHullA (tau h28) T c0 Y R g) (s : Sep c0 Y) (Q : Quo T (tau h28))
    (E t o K H' Z G s' : ℕ) (φ : ℕ → Fin 28) (ok : exits E t o K H' Z G s' = true) (r : Real T (tau h28) D cost 14 K H' Z G s' φ) : Goal :=
  (exitL_sound H s c0_nonneg c0_lt_one c0_two (N14.bounds H s) Q (by norm_num) debt_ok ok r).elim
end L14.Gen
end
#print axioms L14.Gen.exits_sound
