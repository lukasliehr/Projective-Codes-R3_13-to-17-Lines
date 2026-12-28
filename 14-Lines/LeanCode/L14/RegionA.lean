import L14.RegInstA
import L14.Loc
import L14.RegKA_0
import L14.RegKA_1
import L14.RegKA_2

/-! # 14 lines: all lines in a region around the best configuration are congruent to it

A tree of 68 passes with 1503 rows leads from the region into the neighbourhood `61/40000` of `L14/Loc.lean`; branches with an empty interval are impossible. -/

noncomputable section
namespace L14
open Tammes Lines Tammes.Loc.K Lines.LocK
open scoped RealInnerProductSpace

namespace RegA
theorem end0 : finB 61 40000 state15 = true := by decide +kernel
theorem end1 : void state36 = true := by decide +kernel
theorem end2 : void state47 = true := by decide +kernel
theorem end3 : void state68 = true := by decide +kernel
theorem tree : Tree 14 25 edges 61 40000 state0 :=
  .split 37 (42520176)
  (.split 24 (42520176)
   (.step _ step0 <| .step _ step1 <| .step _ step2 <| .step _ step3 <| .step _ step4 <| .step _ step5 <| .step _ step6 <| .step _ step7 <| .step _ step8 <| .step _ step9 <| .step _ step10 <| .step _ step11 <| .step _ step12 <| .step _ step13 <| .step _ step14 <| .near end0)
   (.step _ step15 <| .step _ step16 <| .step _ step17 <| .step _ step18 <| .step _ step19 <| .step _ step20 <| .step _ step21 <| .step _ step22 <| .step _ step23 <| .step _ step24 <| .step _ step25 <| .step _ step26 <| .step _ step27 <| .step _ step28 <| .step _ step29 <| .step _ step30 <| .step _ step31 <| .step _ step32 <| .step _ step33 <| .step _ step34 <| .step _ step35 <| .dead end1))
  (.split 24 (42520176)
   (.step _ step36 <| .step _ step37 <| .step _ step38 <| .step _ step39 <| .step _ step40 <| .step _ step41 <| .step _ step42 <| .step _ step43 <| .step _ step44 <| .step _ step45 <| .step _ step46 <| .dead end2)
   (.step _ step47 <| .step _ step48 <| .step _ step49 <| .step _ step50 <| .step _ step51 <| .step _ step52 <| .step _ step53 <| .step _ step54 <| .step _ step55 <| .step _ step56 <| .step _ step57 <| .step _ step58 <| .step _ step59 <| .step _ step60 <| .step _ step61 <| .step _ step62 <| .step _ step63 <| .step _ step64 <| .step _ step65 <| .step _ step66 <| .step _ step67 <| .dead end3))
theorem wide2 : ok2 14 inst acute = true := by decide +kernel
theorem wide3 : ok3 14 inst acute = true := by decide +kernel
theorem places : placesOk 14 edges inst.E = true := by decide +kernel
theorem start : rgOk inst 100000 780622192785237 (10 ^ 15) region (reps edges) state0 = true := by decide +kernel
theorem inn : rgIn inst 100000 780622192785237 (10 ^ 15) region = true := by decide +kernel
end RegA

/-- **All sets of 14 lines in the region are congruent to the best configuration.** -/
theorem IsX.regionA {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ Z : Fin 14 → V, SepL c Z → NearR RegA.region 100000 faces prod (lift h28 Z) → CongruentL Z X :=
  RefL.region (D := RegA.inst) r rfl RegA.wide2 RegA.wide3 (by decide +kernel) RegA.places (by norm_num) RegA.inn RegA.start (by norm_num) RegA.tree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    r.local_unique (by norm_num)
end L14
#print axioms L14.IsX.regionA
