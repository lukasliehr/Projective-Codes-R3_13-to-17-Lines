import Lines.LocRef
import L13.Map
import L13.LocK

/-! # 13 lines: local uniqueness

`IsX c X`: the lines `X` agree with the table up to `10⁻¹¹` and have exactly the 25 contacts with the inner product `± c`. Then all other coherences are smaller (`IsX.sepc`) and every set of
13 lines with coherence at most `c` near `X` is congruent to `X` (`IsX.local_unique`): the inner products on the edges of the hull may differ by `127/4000`. -/

noncomputable section
namespace L13
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

/-- the coordinates of the points and their antipodes, unit `10⁻¹²` -/
def tab : List (List Int) := LocData.inst.T
/-- the contacts -/
def cont : List (ℕ × ℕ) := LocData.inst.C
/-- the inner products of the table -/
def prod (i j : Fin 26) : ℝ := prodT tab i j

/-- `c`, `X` is the best configuration -/
abbrev IsX (c : ℝ) (X : Fin 13 → V) : Prop := RefL (N := 26) rfl tab cont 768137376314584 768137376314585 c X

theorem sep_ok : sepOk 13 tab cont 768137376314584 25 = true := by decide +kernel
theorem IsX.sepc {c : ℝ} {X : Fin 13 → V} (r : IsX c X) : SepL c X := r.sep sep_ok
theorem IsX.card {c : ℝ} {X : Fin 13 → V} (r : IsX c X) : {p : Fin 13 × Fin 13 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 25 := r.contacts sep_ok

theorem IsX.local_unique {c : ℝ} {X : Fin 13 → V} (r : IsX c X) : SUniqueL h26 c X edges faces prod (127/4000) :=
  RefL.unique (D := LocData.inst) r loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end L13
#print axioms L13.IsX.local_unique
