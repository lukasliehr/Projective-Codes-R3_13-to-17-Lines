import Lines.LocRef
import L17.Map0
import L17.LocK0
import L17.Map1
import L17.LocK1
import L17.Map2
import L17.LocK2
import L17.Map3
import L17.LocK3

/-! # 17 lines: local uniqueness

`IsX c X`: the lines `X` agree with the table up to `10⁻¹¹` and have exactly the 32 contacts with the inner product `± c`. Then all other coherences are smaller (`IsX.sepc`) and every set of
17 lines with coherence at most `c` near `X` is congruent to `X` (`IsX.local_unique`): the inner products on the edges of the hull may differ by `9/2000`. -/

noncomputable section
namespace L17
open Tammes Lines Tammes.Loc.K
open scoped RealInnerProductSpace

/-- the coordinates of the points and their antipodes, unit `10⁻¹²` -/
def tab : List (List Int) := LocData0.inst.T
/-- the contacts -/
def cont : List (ℕ × ℕ) := LocData0.inst.C
/-- the inner products of the table -/
def prod (i j : Fin 34) : ℝ := prodT tab i j

/-- `c`, `X` is the best configuration -/
abbrev IsX (c : ℝ) (X : Fin 17 → V) : Prop := RefL (N := 34) rfl tab cont 816789630879238 816789630879239 c X

theorem sep_ok : sepOk 17 tab cont 816789630879238 32 = true := by decide +kernel
theorem IsX.sepc {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : SepL c X := r.sep sep_ok
theorem IsX.card {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : {p : Fin 17 × Fin 17 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 32 := r.contacts sep_ok

theorem IsX.local_unique0 {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : SUniqueL V0.h34 c X V0.edges V0.faces prod (9/2000) :=
  RefL.unique (D := LocData0.inst) r V0.loc1 V0.loc2 V0.loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData0.inst])

theorem IsX.local_unique1 {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : SUniqueL V1.h34 c X V1.edges V1.faces prod (9/2000) :=
  RefL.unique (D := LocData1.inst) r V1.loc1 V1.loc2 V1.loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData1.inst])

theorem IsX.local_unique2 {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : SUniqueL V2.h34 c X V2.edges V2.faces prod (9/2000) :=
  RefL.unique (D := LocData2.inst) r V2.loc1 V2.loc2 V2.loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData2.inst])

theorem IsX.local_unique3 {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : SUniqueL V3.h34 c X V3.edges V3.faces prod (9/2000) :=
  RefL.unique (D := LocData3.inst) r V3.loc1 V3.loc2 V3.loc3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData3.inst])

end L17
#print axioms L17.IsX.local_unique0
#print axioms L17.IsX.local_unique1
#print axioms L17.IsX.local_unique2
#print axioms L17.IsX.local_unique3
