import L14.CBest_54Join
import Lines.CertSym
import L14.CTabF
import Shared.L14.Map
open Lines Lines.Pair
namespace L14.CBestCover
theorem ofRoute (route : CBestEnds.Route [(rootQ CBestHeader.p0.c.M.EL.length,true)]) : MapQ 14 CBestHeader.p0.c.M.F CBestHeader.p0.c.M.EL ∧ Into (n := 14) (N := 28) h28 c0 CBestHeader.p0.c.M.F CBestHeader.p0.c.M.EL (rootQ CBestHeader.p0.c.M.EL.length) CBestEnds.Es := by
  apply Rows.Symmetry.finish (n := 14) (N := 28) h28 CBestHeader.p0.c.M CQ_eq c0_nonneg c0_lt_one tabsF_good (PT := CBestHeader.p0.PT) (e := 30)
  · have m := (CBestHeader.p0.c.M.ok h28 CQ_eq).1
    exact pathsQ_sound h28 (by unfold c0; norm_num : c0 = (7806222 : ℝ) / 10000000) c0_lt_one (by unfold c0; norm_num) m CBestHeader.p0.q
  · decide +kernel
  · decide +kernel
  · exact route
  · exact List.mem_singleton_self _
theorem cover : MapQ 14 CBestHeader.p0.c.M.F CBestHeader.p0.c.M.EL ∧ Into (n := 14) (N := 28) h28 c0 CBestHeader.p0.c.M.F CBestHeader.p0.c.M.EL (rootQ CBestHeader.p0.c.M.EL.length) CBestEnds.Es := ofRoute CBest_54Join.route5
end L14.CBestCover
