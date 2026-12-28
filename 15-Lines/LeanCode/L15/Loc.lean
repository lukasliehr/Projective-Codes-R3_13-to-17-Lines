import Lines.LocRef
import Shared.L15.Map
import L15.LocK

/-! # 15 lines: local uniqueness

`IsX c X`: the lines `X` agree with the table up to `10⁻¹¹` and have exactly the 30 contacts with the inner product `± c`. Then all other coherences are smaller (`IsX.sepc`) and every set of
15 lines with coherence at most `c` near `X` is congruent to `X` (`IsX.local_unique`): the inner products on the edges of the hull may differ by `11/400`. -/

noncomputable section
namespace L15
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

/-- the coordinates of the points and their antipodes, unit `10⁻¹²` -/
def tab : List (List Int) := LocData.inst.T
/-- the contacts -/
def cont : List (ℕ × ℕ) := LocData.inst.C
/-- the inner products of the table -/
def prod (i j : Fin 30) : ℝ := prodT tab i j

/-- `c`, `X` is the best configuration -/
abbrev IsX (c : ℝ) (X : Fin 15 → V) : Prop := RefL (N := 30) rfl tab cont 786558571135581 786558571135582 c X

theorem sep_ok : sepOk 15 tab cont 786558571135581 30 = true := by decide +kernel
theorem IsX.sepc {c : ℝ} {X : Fin 15 → V} (r : IsX c X) : SepL c X := r.sep sep_ok
theorem IsX.card {c : ℝ} {X : Fin 15 → V} (r : IsX c X) : {p : Fin 15 × Fin 15 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 30 := r.contacts sep_ok

theorem IsX.local_unique {c : ℝ} {X : Fin 15 → V} (r : IsX c X) : SUniqueL h30 c X edges faces prod (11/400) :=
  RefL.unique (D := LocData.inst) r loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end L15
#print axioms L15.IsX.local_unique
