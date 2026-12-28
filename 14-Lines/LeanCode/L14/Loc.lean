import Lines.LocRef
import Shared.L14.Map
import L14.LocK

/-! # 14 lines: local uniqueness

`IsX c X`: the lines `X` agree with the table up to `10⁻¹¹` and have exactly the 26 contacts with the inner product `± c`. Then all other coherences are smaller (`IsX.sepc`) and every set of
14 lines with coherence at most `c` near `X` is congruent to `X` (`IsX.local_unique`): the inner products on the edges of the hull may differ by `61/40000`. -/

noncomputable section
namespace L14
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

/-- the coordinates of the points and their antipodes, unit `10⁻¹²` -/
def tab : List (List Int) := LocData.inst.T
/-- the contacts -/
def cont : List (ℕ × ℕ) := LocData.inst.C
/-- the inner products of the table -/
def prod (i j : Fin 28) : ℝ := prodT tab i j

/-- `c`, `X` is the best configuration -/
abbrev IsX (c : ℝ) (X : Fin 14 → V) : Prop := RefL (N := 28) rfl tab cont 780622192785236 780622192785237 c X

theorem sep_ok : sepOk 14 tab cont 780622192785236 26 = true := by decide +kernel
theorem IsX.sepc {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : SepL c X := r.sep sep_ok
theorem IsX.card {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : {p : Fin 14 × Fin 14 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 26 := r.contacts sep_ok

theorem IsX.local_unique {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : SUniqueL h28 c X edges faces prod (61/40000) :=
  RefL.unique (D := LocData.inst) r loc1 loc2 loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end L14
#print axioms L14.IsX.local_unique
