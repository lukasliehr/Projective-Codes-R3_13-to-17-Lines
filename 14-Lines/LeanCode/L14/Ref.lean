import Lines.Ref
import L14.Loc
import L14.Statement
import L14.RefA
import L14.RefB
import L14.RefC

/-! # 14 lines: the best configuration exists

`exists_X`: a solution of the 26 contact equations near the table (the square system of `L14/RefD.lean`). -/

namespace L14
open Tammes Lines Tammes.RefK

theorem data_ok : RefD.data.check = true := by rw [Data.check, RefD.ref1, RefD.ref2, RefD.ref3, RefD.ref4, RefD.ref5, RefD.ref6, RefD.ref7]; rfl

theorem exists_X : ∃ (c : ℝ) (X : Fin 14 → V), IsX c X := by
  obtain ⟨y, _, r⟩ := exists_refL (n := 14) (N := 28) rfl RefD.data rfl data_ok (by decide +kernel) (C := cont) (by decide +kernel)
  rw [show RefD.data.T = tab by decide +kernel] at r
  exact ⟨_, _, r⟩

/-- the coordinates are those of the table in the statement -/
theorem IsX.table_near {c : ℝ} {X : Fin 14 → V} (r : IsX c X) (i : Fin 14) (m : Fin 3) : |X i m - (table i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11 := by
  have t : ∀ (i : Fin 14) (m : Fin 3), Loc.K.co tab i m = table i m := by decide +kernel
  have := r.near ⟨i, by have := i.2; omega⟩ m
  simp only [lift, i.2, dif_pos] at this
  rw [← t i m]; exact this

/-- the theorem follows from the uniqueness -/
theorem lines14_of_unique (u : ∀ (c : ℝ) (X : Fin 14 → V), IsX c X → ∀ Y : Fin 14 → V, SepL c Y → CongruentL Y X) : Lines14 := by
  obtain ⟨c, X, r⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast r.lo, by exact_mod_cast r.hi, r.sepc, r.table_near, r.card, u c X r⟩

end L14
#print axioms L14.exists_X
#print axioms L14.lines14_of_unique
