import Lines.MainLow
import Lines.Main
import L17.Base
import L17.CTab
import L17.Ref

/-! # 17 lines: the main theorem from its parts

Proved: the hull (Lines/GeoAnti.lean), the best configuration exists and is locally unique (L17/Ref.lean, L17/Loc.lean). Open: the fields of `Parts` (search, certificates;
the search uses the threshold `c0`, the certificates `c1`, L17/CTab.lean),
the facts `P` about the triangulation before the search, and that there are no 18 lines at this threshold. -/

namespace L17
open Tammes Hull27 Lines
open scoped RealInnerProductSpace

/-- the triangulations of the best configuration, one of each type (`V3` is `V0` and `V2` is `V1` in other labels) -/
def ends : List (List (Triple 34)) := [V0.faces, V1.faces]

theorem IsX.c_le1 {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : c ≤ c1 := r.hi.trans (by unfold c1; norm_num)
theorem IsX.c_le {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : c ≤ c0 := r.hi.trans (by unfold c0; norm_num)
theorem IsX.c_nonneg {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : 0 ≤ c := le_trans (by positivity) r.lo

/-- the parts of the proof, for `c`, `X` = the best configuration; `fin` is `fin0` (L17/CEnd0.lean) and `fin1` (L17/CEnd1.lean) -/
abbrev Parts (P : Atlas 34 → Prop) (left : List (List (Triple 34))) (c : ℝ) (X : Fin 17 → V) : Prop := PartsE V0.h34 c0 c1 c P ends left X

/-- **The main theorem from its parts.** -/
theorem lines17_of_parts {P : Atlas 34 → Prop} {left : List (List (Triple 34))} (none : SNoneL 18 c0) (facts : SFactsL V0.h34 c0 P)
    (H : ∀ (c : ℝ) (X : Fin 17 → V), IsX c X → Parts P left c X) : Lines17 :=
  lines17_of_unique fun c X r => (H c X r).unique c0_lt_one r.c_nonneg r.c_le1 c1_le none facts

end L17
#print axioms L17.lines17_of_parts
