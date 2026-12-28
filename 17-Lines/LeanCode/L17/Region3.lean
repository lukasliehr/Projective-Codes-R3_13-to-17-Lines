import L17.RegInst3
import L17.Loc
import L17.RegK3_0
import L17.RegK3_1
import L17.RegK3_2
import L17.RegK3_3
import L17.RegK3_4
import L17.RegK3_5
import L17.RegK3_6
import L17.RegK3_7
import L17.RegK3_8
import L17.RegK3_9
import L17.RegK3_10
import L17.RegK3_11
import L17.RegK3_12
import L17.RegK3_13
import L17.RegK3_14
import L17.RegK3_15
import L17.RegK3_16
import L17.RegK3_17
import L17.RegK3_18
import L17.RegK3_19
import L17.RegK3_20
import L17.RegK3_21
import L17.RegK3_22
import L17.RegK3_23
import L17.RegK3_24
import L17.RegK3_25
import L17.RegK3_26
import L17.RegK3_27
import L17.RegK3_28
import L17.RegK3_29
import L17.RegK3_30
import L17.RegK3_31
import L17.RegK3_32
import L17.RegK3_33
import L17.RegK3_34
import L17.RegK3_35
import L17.RegK3_36
import L17.RegK3_37
import L17.RegK3_38
import L17.RegK3_39
import L17.RegK3_40
import L17.RegK3_41
import L17.RegK3_42
import L17.RegK3_43
import L17.RegK3_44

/-! # 17 lines: all lines in a region around the best configuration are congruent to it

A tree of 266 passes with 6343 rows leads from the region into the neighbourhood `9/2000` of `L17/Loc.lean`; branches with an empty interval are impossible. -/

noncomputable section
namespace L17
open Tammes Lines Tammes.Loc.K Lines.LocK
open scoped RealInnerProductSpace

namespace Reg3
theorem end0 : void state10 = true := by decide +kernel
theorem end1 : void state20 = true := by decide +kernel
theorem end2 : void state25 = true := by decide +kernel
theorem end3 : void state33 = true := by decide +kernel
theorem end4 : void state42 = true := by decide +kernel
theorem end5 : void state47 = true := by decide +kernel
theorem end6 : void state50 = true := by decide +kernel
theorem end7 : void state59 = true := by decide +kernel
theorem end8 : void state68 = true := by decide +kernel
theorem end9 : void state70 = true := by decide +kernel
theorem end10 : void state76 = true := by decide +kernel
theorem end11 : void state84 = true := by decide +kernel
theorem end12 : void state86 = true := by decide +kernel
theorem end13 : void state91 = true := by decide +kernel
theorem end14 : void state96 = true := by decide +kernel
theorem end15 : void state98 = true := by decide +kernel
theorem end16 : void state112 = true := by decide +kernel
theorem end17 : void state114 = true := by decide +kernel
theorem end18 : void state121 = true := by decide +kernel
theorem end19 : void state124 = true := by decide +kernel
theorem end20 : finB 9 2000 state137 = true := by decide +kernel
theorem end21 : void state142 = true := by decide +kernel
theorem end22 : void state165 = true := by decide +kernel
theorem end23 : void state166 = true := by decide +kernel
theorem end24 : void state169 = true := by decide +kernel
theorem end25 : void state181 = true := by decide +kernel
theorem end26 : void state188 = true := by decide +kernel
theorem end27 : void state190 = true := by decide +kernel
theorem end28 : void state197 = true := by decide +kernel
theorem end29 : void state199 = true := by decide +kernel
theorem end30 : void state203 = true := by decide +kernel
theorem end31 : void state209 = true := by decide +kernel
theorem end32 : void state212 = true := by decide +kernel
theorem end33 : void state223 = true := by decide +kernel
theorem end34 : void state227 = true := by decide +kernel
theorem end35 : void state236 = true := by decide +kernel
theorem end36 : void state238 = true := by decide +kernel
theorem end37 : void state250 = true := by decide +kernel
theorem end38 : void state252 = true := by decide +kernel
theorem end39 : void state260 = true := by decide +kernel
theorem end40 : void state262 = true := by decide +kernel
theorem end41 : void state266 = true := by decide +kernel
theorem tree : Tree 17 25 edges 9 2000 state0 :=
  .step _ step0 <| .split 11 (-77211612)
  (.step _ step1 <| .step _ step2 <| .step _ step3 <| .split 32 (72299307)
   (.step _ step4 <| .step _ step5 <| .step _ step6 <| .step _ step7 <| .step _ step8 <| .step _ step9 <| .dead end0)
   (.step _ step10 <| .step _ step11 <| .step _ step12 <| .split 41 (133847628)
    (.step _ step13 <| .step _ step14 <| .step _ step15 <| .split 38 (-66045538)
     (.step _ step16 <| .step _ step17 <| .step _ step18 <| .step _ step19 <| .dead end1)
     (.step _ step20 <| .step _ step21 <| .step _ step22 <| .step _ step23 <| .step _ step24 <| .dead end2))
    (.step _ step25 <| .step _ step26 <| .step _ step27 <| .split 38 (-66045538)
     (.step _ step28 <| .step _ step29 <| .step _ step30 <| .step _ step31 <| .step _ step32 <| .dead end3)
     (.step _ step33 <| .step _ step34 <| .step _ step35 <| .split 39 (69260699)
      (.step _ step36 <| .step _ step37 <| .step _ step38 <| .split 41 (238745044)
       (.step _ step39 <| .step _ step40 <| .step _ step41 <| .dead end4)
       (.step _ step42 <| .step _ step43 <| .step _ step44 <| .split 41 (289794664)
        (.step _ step45 <| .step _ step46 <| .dead end5)
        (.step _ step47 <| .step _ step48 <| .step _ step49 <| .dead end6)))
      (.step _ step50 <| .step _ step51 <| .step _ step52 <| .split 11 (-199667080)
       (.step _ step53 <| .step _ step54 <| .step _ step55 <| .split 32 (171385864)
        (.step _ step56 <| .step _ step57 <| .step _ step58 <| .dead end7)
        (.step _ step59 <| .step _ step60 <| .step _ step61 <| .split 38 (12600843)
         (.step _ step62 <| .step _ step63 <| .step _ step64 <| .split 11 (-260894814)
          (.step _ step65 <| .step _ step66 <| .step _ step67 <| .dead end8)
          (.step _ step68 <| .step _ step69 <| .dead end9))
         (.step _ step70 <| .step _ step71 <| .step _ step72 <| .split 41 (265119638)
          (.step _ step73 <| .step _ step74 <| .step _ step75 <| .dead end10)
          (.step _ step76 <| .step _ step77 <| .step _ step78 <| .split 39 (121868729)
           (.step _ step79 <| .step _ step80 <| .step _ step81 <| .split 38 (51924034)
            (.step _ step82 <| .step _ step83 <| .dead end11)
            (.step _ step84 <| .step _ step85 <| .dead end12))
           (.step _ step86 <| .step _ step87 <| .step _ step88 <| .step _ step89 <| .step _ step90 <| .dead end13)))))
       (.step _ step91 <| .step _ step92 <| .step _ step93 <| .split 38 (12600843)
        (.step _ step94 <| .step _ step95 <| .dead end14)
        (.step _ step96 <| .step _ step97 <| .dead end15)))))))
  (.step _ step98 <| .step _ step99 <| .step _ step100 <| .split 41 (88069368)
   (.step _ step101 <| .step _ step102 <| .step _ step103 <| .split 41 (-39717179)
    (.step _ step104 <| .step _ step105 <| .step _ step106 <| .split 32 (51699097)
     (.step _ step107 <| .step _ step108 <| .step _ step109 <| .split 32 (-52592775)
      (.step _ step110 <| .step _ step111 <| .dead end16)
      (.step _ step112 <| .step _ step113 <| .dead end17))
     (.step _ step114 <| .step _ step115 <| .step _ step116 <| .split 38 (-94725720)
      (.step _ step117 <| .step _ step118 <| .step _ step119 <| .step _ step120 <| .dead end18)
      (.step _ step121 <| .step _ step122 <| .step _ step123 <| .dead end19)))
    (.step _ step124 <| .step _ step125 <| .step _ step126 <| .split 32 (51699097)
     (.step _ step127 <| .step _ step128 <| .step _ step129 <| .split 11 (45243857)
      (.step _ step130 <| .step _ step131 <| .step _ step132 <| .step _ step133 <| .step _ step134 <| .step _ step135 <| .step _ step136 <| .near end20)
      (.step _ step137 <| .step _ step138 <| .step _ step139 <| .step _ step140 <| .step _ step141 <| .dead end21))
     (.step _ step142 <| .step _ step143 <| .step _ step144 <| .split 38 (-66045538)
      (.step _ step145 <| .step _ step146 <| .step _ step147 <| .split 11 (45243857)
       (.step _ step148 <| .step _ step149 <| .step _ step150 <| .split 32 (161085759)
        (.step _ step151 <| .step _ step152 <| .step _ step153 <| .step _ step154 <| .split 39 (112531198)
         (.step _ step155 <| .step _ step156 <| .step _ step157 <| .step _ step158 <| .split 38 (-87857749)
          (.step _ step159 <| .step _ step160 <| .step _ step161 <| .step _ step162 <| .split 37 (-97656154)
           (.step _ step163 <| .step _ step164 <| .dead end22)
           (.step _ step165 <| .dead end23))
          (.step _ step166 <| .step _ step167 <| .step _ step168 <| .dead end24))
         (.step _ step169 <| .step _ step170 <| .step _ step171 <| .step _ step172 <| .step _ step173 <| .split 38 (-119418447)
          (.step _ step174 <| .step _ step175 <| .step _ step176 <| .step _ step177 <| .split 39 (128223522)
           (.step _ step178 <| .step _ step179 <| .step _ step180 <| .dead end25)
           (.step _ step181 <| .step _ step182 <| .step _ step183 <| .step _ step184 <| .step _ step185 <| .split 37 (-126316362)
            (.step _ step186 <| .step _ step187 <| .dead end26)
            (.step _ step188 <| .step _ step189 <| .dead end27)))
          (.step _ step190 <| .step _ step191 <| .step _ step192 <| .step _ step193 <| .step _ step194 <| .split 37 (-113883381)
           (.step _ step195 <| .step _ step196 <| .dead end28)
           (.step _ step197 <| .step _ step198 <| .dead end29))))
        (.step _ step199 <| .step _ step200 <| .step _ step201 <| .step _ step202 <| .dead end30))
       (.step _ step203 <| .step _ step204 <| .step _ step205 <| .split 32 (158997978)
        (.step _ step206 <| .step _ step207 <| .step _ step208 <| .dead end31)
        (.step _ step209 <| .step _ step210 <| .step _ step211 <| .dead end32)))
      (.step _ step212 <| .step _ step213 <| .step _ step214 <| .split 11 (45243857)
       (.step _ step215 <| .step _ step216 <| .step _ step217 <| .step _ step218 <| .step _ step219 <| .step _ step220 <| .step _ step221 <| .step _ step222 <| .dead end33)
       (.step _ step223 <| .step _ step224 <| .step _ step225 <| .step _ step226 <| .dead end34)))))
   (.step _ step227 <| .step _ step228 <| .step _ step229 <| .split 32 (51699097)
    (.step _ step230 <| .step _ step231 <| .step _ step232 <| .split 11 (45243857)
     (.step _ step233 <| .step _ step234 <| .step _ step235 <| .dead end35)
     (.step _ step236 <| .step _ step237 <| .dead end36))
    (.step _ step238 <| .step _ step239 <| .step _ step240 <| .split 41 (215855914)
     (.step _ step241 <| .step _ step242 <| .step _ step243 <| .split 38 (-66045538)
      (.step _ step244 <| .step _ step245 <| .step _ step246 <| .split 11 (45243857)
       (.step _ step247 <| .step _ step248 <| .step _ step249 <| .dead end37)
       (.step _ step250 <| .step _ step251 <| .dead end38))
      (.step _ step252 <| .step _ step253 <| .step _ step254 <| .split 11 (45243857)
       (.step _ step255 <| .step _ step256 <| .step _ step257 <| .step _ step258 <| .step _ step259 <| .dead end39)
       (.step _ step260 <| .step _ step261 <| .dead end40)))
     (.step _ step262 <| .step _ step263 <| .step _ step264 <| .step _ step265 <| .dead end41))))
theorem wide2 : ok2 17 inst acute = true := by decide +kernel
theorem wide3 : ok3 17 inst acute = true := by decide +kernel
theorem places : placesOk 17 edges inst.E = true := by decide +kernel
theorem start : rgOk inst 100000 816789630879239 (10 ^ 15) region (reps edges) state0 = true := by decide +kernel
theorem inn : rgIn inst 100000 816789630879239 (10 ^ 15) region = true := by decide +kernel
end Reg3

/-- **All sets of 17 lines in the region are congruent to the best configuration.** -/
theorem IsX.region3 {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : ∀ Z : Fin 17 → V, SepL c Z → NearR Reg3.region 100000 V3.faces prod (lift V3.h34 Z) → CongruentL Z X :=
  RefL.region (D := Reg3.inst) r rfl Reg3.wide2 Reg3.wide3 (by decide +kernel) Reg3.places (by norm_num) Reg3.inn Reg3.start (by norm_num) Reg3.tree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    r.local_unique3 (by norm_num)
end L17
#print axioms L17.IsX.region3
