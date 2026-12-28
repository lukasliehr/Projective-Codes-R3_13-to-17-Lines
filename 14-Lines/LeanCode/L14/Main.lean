import Lines.MainLow
import Lines.Main
import Shared.L14.Base
import L14.Ref
import Lines.Model

/-! # 14 lines: the main theorem from its parts

Proved: the hull (Lines/GeoAnti.lean), the best configuration exists and is locally unique (L14/Ref.lean, L14/Loc.lean). Open: the fields of `Parts` (search, certificates),
the facts `P` about the triangulation before the search, and that there are no 15 lines at this threshold. -/

namespace L14
open Tammes Hull27 Lines
open scoped RealInnerProductSpace

/-- the triangulation of the best configuration -/
def ends : List (List (Triple 28)) := [faces]

theorem IsX.c_le {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : c ≤ c0 := r.hi.trans (by unfold c0; norm_num)
theorem IsX.c_nonneg {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : 0 ≤ c := le_trans (by positivity) r.lo

/-- the parts of the proof, for `c`, `X` = the best configuration -/
abbrev Parts (P : Atlas 28 → Prop) (left : List (List (Triple 28))) (c : ℝ) (X : Fin 14 → V) : Prop := PartsE h28 c0 c0 c P ends left X

/-- **The main theorem from its parts.** -/
theorem lines14_of_parts {P : Atlas 28 → Prop} {left : List (List (Triple 28))} (none : SNoneL 15 c0) (facts : SFactsL h28 c0 P)
    (H : ∀ (c : ℝ) (X : Fin 14 → V), IsX c X → Parts P left c X) : Lines14 :=
  lines14_of_unique fun c X r => (H c X r).unique c0_lt_one r.c_nonneg r.c_le le_rfl none facts

end L14
#print axioms L14.lines14_of_parts
