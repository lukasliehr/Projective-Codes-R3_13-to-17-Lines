import Lines.MainEnd
import Lines.Main
import L13.Base
import L13.Ref
import Lines.Model

/-! # 13 lines: the main theorem from its parts

Proved: the hull (Lines/GeoAnti.lean), the best configuration exists and is locally unique (L13/Ref.lean, L13/Loc.lean). Open: the fields of `Parts` (search, certificates),
the facts `P` about the triangulation before the search, and that there are no 14 lines at this threshold. -/

namespace L13
open Tammes Hull27 Lines
open scoped RealInnerProductSpace

/-- the triangulations of the best configuration with their edges -/
def ends : List (List (Fin 26 × Fin 26) × List (Triple 26)) := [(edges, faces)]

theorem IsX.c_le {c : ℝ} {X : Fin 13 → V} (r : IsX c X) : c ≤ c0 := r.hi.trans (by unfold c0; norm_num)
theorem IsX.c_nonneg {c : ℝ} {X : Fin 13 → V} (r : IsX c X) : 0 ≤ c := le_trans (by positivity) r.lo

/-- the parts of the proof, for `c`, `X` = the best configuration -/
abbrev Parts (P : Atlas 26 → Prop) (left : List (List (Triple 26))) (c : ℝ) : Prop := PartsL h26 c0 c P ends left [prod] (127/4000)

/-- **The main theorem from its parts.** -/
theorem lines13_of_parts {P : Atlas 26 → Prop} {left : List (List (Triple 26))} (none : SNoneL 14 c0) (facts : SFactsL h26 c0 P)
    (H : ∀ (c : ℝ) (X : Fin 13 → V), IsX c X → Parts P left c) : Lines13 :=
  lines13_of_unique fun c X r => (H c X r).unique c0_lt_one r.c_nonneg r.c_le none facts fun e m p mp => by
    rw [List.mem_singleton.mp mp]
    rw [List.mem_singleton.mp m]; exact r.local_unique


end L13
#print axioms L13.lines13_of_parts
