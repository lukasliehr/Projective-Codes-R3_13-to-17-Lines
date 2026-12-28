import L17.RegInst0
import L17.Loc
import L17.RegK0_0
import L17.RegK0_1
import L17.RegK0_2
import L17.RegK0_3
import L17.RegK0_4
import L17.RegK0_5
import L17.RegK0_6
import L17.RegK0_7
import L17.RegK0_8
import L17.RegK0_9
import L17.RegK0_10
import L17.RegK0_11
import L17.RegK0_12
import L17.RegK0_13
import L17.RegK0_14
import L17.RegK0_15
import L17.RegK0_16
import L17.RegK0_17
import L17.RegK0_18
import L17.RegK0_19
import L17.RegK0_20
import L17.RegK0_21
import L17.RegK0_22
import L17.RegK0_23
import L17.RegK0_24
import L17.RegK0_25
import L17.RegK0_26
import L17.RegK0_27
import L17.RegK0_28
import L17.RegK0_29
import L17.RegK0_30
import L17.RegK0_31
import L17.RegK0_32
import L17.RegK0_33
import L17.RegK0_34
import L17.RegK0_35
import L17.RegK0_36
import L17.RegK0_37
import L17.RegK0_38
import L17.RegK0_39
import L17.RegK0_40
import L17.RegK0_41
import L17.RegK0_42
import L17.RegK0_43

/-! # 17 lines: all lines in a region around the best configuration are congruent to it

A tree of 264 passes with 6373 rows leads from the region into the neighbourhood `9/2000` of `L17/Loc.lean`; branches with an empty interval are impossible. -/

noncomputable section
namespace L17
open Tammes Lines Tammes.Loc.K Lines.LocK
open scoped RealInnerProductSpace

namespace Reg0
theorem end0 : void state9 = true := by decide +kernel
theorem end1 : void state19 = true := by decide +kernel
theorem end2 : void state24 = true := by decide +kernel
theorem end3 : void state33 = true := by decide +kernel
theorem end4 : void state42 = true := by decide +kernel
theorem end5 : void state47 = true := by decide +kernel
theorem end6 : void state50 = true := by decide +kernel
theorem end7 : void state59 = true := by decide +kernel
theorem end8 : void state68 = true := by decide +kernel
theorem end9 : void state71 = true := by decide +kernel
theorem end10 : void state76 = true := by decide +kernel
theorem end11 : void state84 = true := by decide +kernel
theorem end12 : void state86 = true := by decide +kernel
theorem end13 : void state89 = true := by decide +kernel
theorem end14 : void state94 = true := by decide +kernel
theorem end15 : void state96 = true := by decide +kernel
theorem end16 : finB 9 2000 state112 = true := by decide +kernel
theorem end17 : void state118 = true := by decide +kernel
theorem end18 : void state129 = true := by decide +kernel
theorem end19 : void state133 = true := by decide +kernel
theorem end20 : void state157 = true := by decide +kernel
theorem end21 : void state158 = true := by decide +kernel
theorem end22 : void state161 = true := by decide +kernel
theorem end23 : void state173 = true := by decide +kernel
theorem end24 : void state180 = true := by decide +kernel
theorem end25 : void state182 = true := by decide +kernel
theorem end26 : void state189 = true := by decide +kernel
theorem end27 : void state191 = true := by decide +kernel
theorem end28 : void state196 = true := by decide +kernel
theorem end29 : void state203 = true := by decide +kernel
theorem end30 : void state207 = true := by decide +kernel
theorem end31 : void state218 = true := by decide +kernel
theorem end32 : void state222 = true := by decide +kernel
theorem end33 : void state230 = true := by decide +kernel
theorem end34 : void state244 = true := by decide +kernel
theorem end35 : void state247 = true := by decide +kernel
theorem end36 : void state255 = true := by decide +kernel
theorem end37 : void state257 = true := by decide +kernel
theorem end38 : void state262 = true := by decide +kernel
theorem end39 : void state264 = true := by decide +kernel
theorem tree : Tree 17 25 edges 9 2000 state0 :=
  .step _ step0 <| .split 13 (-77211612)
  (.step _ step1 <| .step _ step2 <| .step _ step3 <| .split 32 (80807123)
   (.step _ step4 <| .step _ step5 <| .step _ step6 <| .step _ step7 <| .step _ step8 <| .dead end0)
   (.step _ step9 <| .step _ step10 <| .step _ step11 <| .split 41 (133744148)
    (.step _ step12 <| .step _ step13 <| .step _ step14 <| .split 38 (-66045538)
     (.step _ step15 <| .step _ step16 <| .step _ step17 <| .step _ step18 <| .dead end1)
     (.step _ step19 <| .step _ step20 <| .step _ step21 <| .step _ step22 <| .step _ step23 <| .dead end2))
    (.step _ step24 <| .step _ step25 <| .step _ step26 <| .split 38 (-66045538)
     (.step _ step27 <| .step _ step28 <| .step _ step29 <| .step _ step30 <| .step _ step31 <| .step _ step32 <| .dead end3)
     (.step _ step33 <| .step _ step34 <| .step _ step35 <| .split 39 (66070722)
      (.step _ step36 <| .step _ step37 <| .step _ step38 <| .split 41 (238693304)
       (.step _ step39 <| .step _ step40 <| .step _ step41 <| .dead end4)
       (.step _ step42 <| .step _ step43 <| .step _ step44 <| .split 41 (289699010)
        (.step _ step45 <| .step _ step46 <| .dead end5)
        (.step _ step47 <| .step _ step48 <| .step _ step49 <| .dead end6)))
      (.step _ step50 <| .step _ step51 <| .step _ step52 <| .split 13 (-199667080)
       (.step _ step53 <| .step _ step54 <| .step _ step55 <| .split 32 (175639772)
        (.step _ step56 <| .step _ step57 <| .step _ step58 <| .dead end7)
        (.step _ step59 <| .step _ step60 <| .step _ step61 <| .split 38 (12600843)
         (.step _ step62 <| .step _ step63 <| .step _ step64 <| .split 13 (-260894814)
          (.step _ step65 <| .step _ step66 <| .step _ step67 <| .dead end8)
          (.step _ step68 <| .step _ step69 <| .step _ step70 <| .dead end9))
         (.step _ step71 <| .step _ step72 <| .step _ step73 <| .split 41 (265891402)
          (.step _ step74 <| .step _ step75 <| .dead end10)
          (.step _ step76 <| .step _ step77 <| .step _ step78 <| .split 39 (120104087)
           (.step _ step79 <| .step _ step80 <| .step _ step81 <| .split 37 (-89845751)
            (.step _ step82 <| .step _ step83 <| .dead end11)
            (.step _ step84 <| .step _ step85 <| .dead end12))
           (.step _ step86 <| .step _ step87 <| .step _ step88 <| .dead end13)))))
       (.step _ step89 <| .step _ step90 <| .step _ step91 <| .split 32 (175639772)
        (.step _ step92 <| .step _ step93 <| .dead end14)
        (.step _ step94 <| .step _ step95 <| .dead end15)))))))
  (.step _ step96 <| .step _ step97 <| .step _ step98 <| .split 41 (88069368)
   (.step _ step99 <| .step _ step100 <| .step _ step101 <| .split 32 (51699097)
    (.step _ step102 <| .step _ step103 <| .step _ step104 <| .split 13 (45243857)
     (.step _ step105 <| .step _ step106 <| .step _ step107 <| .step _ step108 <| .step _ step109 <| .step _ step110 <| .step _ step111 <| .near end16)
     (.step _ step112 <| .step _ step113 <| .step _ step114 <| .step _ step115 <| .step _ step116 <| .step _ step117 <| .dead end17))
    (.step _ step118 <| .step _ step119 <| .step _ step120 <| .split 41 (-32855537)
     (.step _ step121 <| .step _ step122 <| .step _ step123 <| .split 13 (45243857)
      (.step _ step124 <| .step _ step125 <| .step _ step126 <| .step _ step127 <| .step _ step128 <| .dead end18)
      (.step _ step129 <| .step _ step130 <| .step _ step131 <| .step _ step132 <| .dead end19))
     (.step _ step133 <| .step _ step134 <| .step _ step135 <| .split 38 (-66045538)
      (.step _ step136 <| .step _ step137 <| .step _ step138 <| .split 13 (45243857)
       (.step _ step139 <| .step _ step140 <| .step _ step141 <| .split 32 (161085759)
        (.step _ step142 <| .step _ step143 <| .step _ step144 <| .step _ step145 <| .step _ step146 <| .split 39 (111837684)
         (.step _ step147 <| .step _ step148 <| .step _ step149 <| .step _ step150 <| .split 38 (-87465061)
          (.step _ step151 <| .step _ step152 <| .step _ step153 <| .step _ step154 <| .split 37 (-97089486)
           (.step _ step155 <| .step _ step156 <| .dead end20)
           (.step _ step157 <| .dead end21))
          (.step _ step158 <| .step _ step159 <| .step _ step160 <| .dead end22))
         (.step _ step161 <| .step _ step162 <| .step _ step163 <| .step _ step164 <| .step _ step165 <| .split 38 (-119233006)
          (.step _ step166 <| .step _ step167 <| .step _ step168 <| .step _ step169 <| .split 39 (128145968)
           (.step _ step170 <| .step _ step171 <| .step _ step172 <| .dead end23)
           (.step _ step173 <| .step _ step174 <| .step _ step175 <| .step _ step176 <| .step _ step177 <| .split 37 (-126244381)
            (.step _ step178 <| .step _ step179 <| .dead end24)
            (.step _ step180 <| .step _ step181 <| .dead end25)))
          (.step _ step182 <| .step _ step183 <| .step _ step184 <| .step _ step185 <| .step _ step186 <| .split 37 (-113483260)
           (.step _ step187 <| .step _ step188 <| .dead end26)
           (.step _ step189 <| .step _ step190 <| .dead end27))))
        (.step _ step191 <| .step _ step192 <| .step _ step193 <| .step _ step194 <| .step _ step195 <| .dead end28))
       (.step _ step196 <| .step _ step197 <| .step _ step198 <| .split 32 (161085759)
        (.step _ step199 <| .step _ step200 <| .step _ step201 <| .step _ step202 <| .dead end29)
        (.step _ step203 <| .step _ step204 <| .step _ step205 <| .step _ step206 <| .dead end30)))
      (.step _ step207 <| .step _ step208 <| .step _ step209 <| .split 13 (45243857)
       (.step _ step210 <| .step _ step211 <| .step _ step212 <| .step _ step213 <| .step _ step214 <| .step _ step215 <| .step _ step216 <| .step _ step217 <| .dead end31)
       (.step _ step218 <| .step _ step219 <| .step _ step220 <| .step _ step221 <| .dead end32)))))
   (.step _ step222 <| .step _ step223 <| .step _ step224 <| .split 32 (51699097)
    (.step _ step225 <| .step _ step226 <| .step _ step227 <| .step _ step228 <| .step _ step229 <| .dead end33)
    (.step _ step230 <| .step _ step231 <| .step _ step232 <| .split 41 (215855914)
     (.step _ step233 <| .step _ step234 <| .step _ step235 <| .split 38 (-66045538)
      (.step _ step236 <| .step _ step237 <| .step _ step238 <| .split 13 (45243857)
       (.step _ step239 <| .step _ step240 <| .step _ step241 <| .step _ step242 <| .step _ step243 <| .dead end34)
       (.step _ step244 <| .step _ step245 <| .step _ step246 <| .dead end35))
      (.step _ step247 <| .step _ step248 <| .step _ step249 <| .split 13 (45243857)
       (.step _ step250 <| .step _ step251 <| .step _ step252 <| .step _ step253 <| .step _ step254 <| .dead end36)
       (.step _ step255 <| .step _ step256 <| .dead end37)))
     (.step _ step257 <| .step _ step258 <| .step _ step259 <| .split 37 (-64424361)
      (.step _ step260 <| .step _ step261 <| .dead end38)
      (.step _ step262 <| .step _ step263 <| .dead end39)))))
theorem wide2 : ok2 17 inst acute = true := by decide +kernel
theorem wide3 : ok3 17 inst acute = true := by decide +kernel
theorem places : placesOk 17 edges inst.E = true := by decide +kernel
theorem start : rgOk inst 100000 816789630879239 (10 ^ 15) region (reps edges) state0 = true := by decide +kernel
theorem inn : rgIn inst 100000 816789630879239 (10 ^ 15) region = true := by decide +kernel
end Reg0

/-- **All sets of 17 lines in the region are congruent to the best configuration.** -/
theorem IsX.region0 {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : ∀ Z : Fin 17 → V, SepL c Z → NearR Reg0.region 100000 V0.faces prod (lift V0.h34 Z) → CongruentL Z X :=
  RefL.region (D := Reg0.inst) r rfl Reg0.wide2 Reg0.wide3 (by decide +kernel) Reg0.places (by norm_num) Reg0.inn Reg0.start (by norm_num) Reg0.tree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    r.local_unique0 (by norm_num)
end L17
#print axioms L17.IsX.region0
