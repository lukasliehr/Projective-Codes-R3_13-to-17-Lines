import Lines.MainEnd
import Lines.Main
import Shared.L15.Base
import L15.IsX

/-! # 15 lines: the main theorem from its parts

The hull is that of `Lines/GeoAnti.lean`; the best configuration exists and is locally unique (`L15/IsX.lean`, `L15/Loc.lean`). The other parts are the hypotheses: the fields of `Parts` (the search and the
certificates), the facts `P` about the triangulation before the search, and that there are no 16 lines with coherence at most `c0`. -/

namespace L15
open Tammes Hull27 Lines
open scoped RealInnerProductSpace

/-- the triangulations of the best configuration with their edges -/
def ends : List (List (Fin 30 × Fin 30) × List (Triple 30)) := [(edges, faces)]

theorem IsX.c_le {c : ℝ} {X : Fin 15 → V} (r : IsX c X) : c ≤ c0 := r.hi.trans (by unfold c0; norm_num)
theorem IsX.c_nonneg {c : ℝ} {X : Fin 15 → V} (r : IsX c X) : 0 ≤ c := le_trans (by positivity) r.lo

/-- the parts of the proof, for `c`, `X` = the best configuration -/
abbrev Parts (P : Atlas 30 → Prop) (left : List (List (Triple 30))) (c : ℝ) : Prop := PartsL h30 c0 c P ends left [prod] (11/400)

/-- **The main theorem from its parts.** -/
theorem lines15_of_parts {P : Atlas 30 → Prop} {left : List (List (Triple 30))} (none : SNoneL 16 c0) (facts : SFactsL h30 c0 P)
    (H : ∀ (c : ℝ) (X : Fin 15 → V), IsX c X → Parts P left c) : Lines15 :=
  lines15_of_unique fun c X r => (H c X r).unique c0_lt_one r.c_nonneg r.c_le none facts fun e m p mp => by
    rw [List.mem_singleton.mp mp]
    rw [List.mem_singleton.mp m]; exact r.local_unique


end L15
#print axioms L15.lines15_of_parts
