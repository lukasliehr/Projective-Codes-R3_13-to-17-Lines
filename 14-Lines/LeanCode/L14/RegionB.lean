import L14.RegInstB
import L14.Loc
import L14.RegKB_0
import L14.RegKB_1
import L14.RegKB_2
import L14.RegKB_3
import L14.RegKB_4
import L14.RegKB_5

/-! # 14 lines: all lines in a region around the best configuration are congruent to it

A tree of 128 passes with 2870 rows leads from the region into the neighbourhood `61/40000` of `L14/Loc.lean`; branches with an empty interval are impossible. -/

noncomputable section
namespace L14
open Tammes Lines Tammes.Loc.K Lines.LocK
open scoped RealInnerProductSpace

namespace RegB
theorem end0 : finB 61 40000 state10 = true := by decide +kernel
theorem end1 : void state16 = true := by decide +kernel
theorem end2 : void state24 = true := by decide +kernel
theorem end3 : void state31 = true := by decide +kernel
theorem end4 : void state43 = true := by decide +kernel
theorem end5 : void state45 = true := by decide +kernel
theorem end6 : void state62 = true := by decide +kernel
theorem end7 : void state66 = true := by decide +kernel
theorem end8 : void state75 = true := by decide +kernel
theorem end9 : void state77 = true := by decide +kernel
theorem end10 : void state87 = true := by decide +kernel
theorem end11 : void state108 = true := by decide +kernel
theorem end12 : void state111 = true := by decide +kernel
theorem end13 : void state125 = true := by decide +kernel
theorem end14 : void state128 = true := by decide +kernel
theorem tree : Tree 14 25 edges 61 40000 state0 :=
  .split 37 (51969104)
  (.split 37 (42520176)
   (.split 24 (42520176)
    (.step _ step0 <| .step _ step1 <| .step _ step2 <| .step _ step3 <| .step _ step4 <| .step _ step5 <| .step _ step6 <| .step _ step7 <| .step _ step8 <| .step _ step9 <| .near end0)
    (.step _ step10 <| .step _ step11 <| .step _ step12 <| .step _ step13 <| .step _ step14 <| .step _ step15 <| .dead end1))
   (.split 24 (42520176)
    (.step _ step16 <| .step _ step17 <| .step _ step18 <| .step _ step19 <| .step _ step20 <| .step _ step21 <| .step _ step22 <| .step _ step23 <| .dead end2)
    (.step _ step24 <| .step _ step25 <| .step _ step26 <| .step _ step27 <| .step _ step28 <| .step _ step29 <| .step _ step30 <| .dead end3)))
  (.split 24 (42520176)
   (.split 37 (62277026)
    (.step _ step31 <| .step _ step32 <| .step _ step33 <| .step _ step34 <| .step _ step35 <| .step _ step36 <| .step _ step37 <| .step _ step38 <| .step _ step39 <| .step _ step40 <| .split 32 (12228431)
     (.step _ step41 <| .step _ step42 <| .dead end4)
     (.step _ step43 <| .step _ step44 <| .dead end5))
    (.step _ step45 <| .step _ step46 <| .step _ step47 <| .step _ step48 <| .step _ step49 <| .step _ step50 <| .step _ step51 <| .step _ step52 <| .split 32 (14849170)
     (.step _ step53 <| .step _ step54 <| .step _ step55 <| .step _ step56 <| .step _ step57 <| .split 31 (-39832384)
      (.step _ step58 <| .step _ step59 <| .step _ step60 <| .step _ step61 <| .dead end6)
      (.step _ step62 <| .step _ step63 <| .step _ step64 <| .step _ step65 <| .dead end7))
     (.step _ step66 <| .step _ step67 <| .step _ step68 <| .step _ step69 <| .step _ step70 <| .step _ step71 <| .step _ step72 <| .split 31 (-52636617)
      (.step _ step73 <| .step _ step74 <| .dead end8)
      (.step _ step75 <| .step _ step76 <| .dead end9))))
   (.split 37 (62277026)
    (.step _ step77 <| .step _ step78 <| .step _ step79 <| .step _ step80 <| .step _ step81 <| .step _ step82 <| .step _ step83 <| .step _ step84 <| .step _ step85 <| .step _ step86 <| .dead end10)
    (.step _ step87 <| .step _ step88 <| .step _ step89 <| .step _ step90 <| .step _ step91 <| .step _ step92 <| .step _ step93 <| .step _ step94 <| .step _ step95 <| .step _ step96 <| .step _ step97 <| .step _ step98 <| .split 31 (-41734172)
     (.step _ step99 <| .step _ step100 <| .step _ step101 <| .step _ step102 <| .step _ step103 <| .step _ step104 <| .step _ step105 <| .split 33 (25783247)
      (.step _ step106 <| .step _ step107 <| .dead end11)
      (.step _ step108 <| .step _ step109 <| .step _ step110 <| .dead end12))
     (.step _ step111 <| .step _ step112 <| .step _ step113 <| .step _ step114 <| .step _ step115 <| .step _ step116 <| .split 19 (35687887)
      (.step _ step117 <| .step _ step118 <| .step _ step119 <| .step _ step120 <| .step _ step121 <| .step _ step122 <| .step _ step123 <| .step _ step124 <| .dead end13)
      (.step _ step125 <| .step _ step126 <| .step _ step127 <| .dead end14)))))
theorem wide2 : ok2 14 inst acute = true := by decide +kernel
theorem wide3 : ok3 14 inst acute = true := by decide +kernel
theorem places : placesOk 14 edges inst.E = true := by decide +kernel
theorem start : rgOk inst 100000 780622192785237 (10 ^ 15) region (reps edges) state0 = true := by decide +kernel
theorem inn : rgIn inst 100000 780622192785237 (10 ^ 15) region = true := by decide +kernel
end RegB

/-- **All sets of 14 lines in the region are congruent to the best configuration.** -/
theorem IsX.regionB {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ Z : Fin 14 → V, SepL c Z → NearR RegB.region 100000 faces prod (lift h28 Z) → CongruentL Z X :=
  RefL.region (D := RegB.inst) r rfl RegB.wide2 RegB.wide3 (by decide +kernel) RegB.places (by norm_num) RegB.inn RegB.start (by norm_num) RegB.tree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    r.local_unique (by norm_num)
end L14
#print axioms L14.IsX.regionB
