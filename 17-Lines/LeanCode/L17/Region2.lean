import L17.RegInst2
import L17.Loc
import L17.RegK2_0
import L17.RegK2_1
import L17.RegK2_2
import L17.RegK2_3
import L17.RegK2_4
import L17.RegK2_5
import L17.RegK2_6
import L17.RegK2_7
import L17.RegK2_8
import L17.RegK2_9
import L17.RegK2_10
import L17.RegK2_11
import L17.RegK2_12
import L17.RegK2_13
import L17.RegK2_14
import L17.RegK2_15
import L17.RegK2_16
import L17.RegK2_17
import L17.RegK2_18
import L17.RegK2_19
import L17.RegK2_20
import L17.RegK2_21
import L17.RegK2_22
import L17.RegK2_23
import L17.RegK2_24
import L17.RegK2_25
import L17.RegK2_26
import L17.RegK2_27
import L17.RegK2_28
import L17.RegK2_29
import L17.RegK2_30
import L17.RegK2_31
import L17.RegK2_32
import L17.RegK2_33
import L17.RegK2_34
import L17.RegK2_35
import L17.RegK2_36
import L17.RegK2_37
import L17.RegK2_38
import L17.RegK2_39
import L17.RegK2_40
import L17.RegK2_41
import L17.RegK2_42
import L17.RegK2_43
import L17.RegK2_44
import L17.RegK2_45
import L17.RegK2_46

/-! # 17 lines: all lines in a region around the best configuration are congruent to it

A tree of 277 passes with 6571 rows leads from the region into the neighbourhood `9/2000` of `L17/Loc.lean`; branches with an empty interval are impossible. -/

noncomputable section
namespace L17
open Tammes Lines Tammes.Loc.K Lines.LocK
open scoped RealInnerProductSpace

namespace Reg2
theorem end0 : void state9 = true := by decide +kernel
theorem end1 : void state19 = true := by decide +kernel
theorem end2 : void state24 = true := by decide +kernel
theorem end3 : void state33 = true := by decide +kernel
theorem end4 : void state42 = true := by decide +kernel
theorem end5 : void state47 = true := by decide +kernel
theorem end6 : void state50 = true := by decide +kernel
theorem end7 : void state60 = true := by decide +kernel
theorem end8 : void state68 = true := by decide +kernel
theorem end9 : void state75 = true := by decide +kernel
theorem end10 : void state77 = true := by decide +kernel
theorem end11 : void state85 = true := by decide +kernel
theorem end12 : void state88 = true := by decide +kernel
theorem end13 : void state94 = true := by decide +kernel
theorem end14 : void state100 = true := by decide +kernel
theorem end15 : void state102 = true := by decide +kernel
theorem end16 : finB 9 2000 state119 = true := by decide +kernel
theorem end17 : void state125 = true := by decide +kernel
theorem end18 : void state128 = true := by decide +kernel
theorem end19 : void state139 = true := by decide +kernel
theorem end20 : void state142 = true := by decide +kernel
theorem end21 : void state166 = true := by decide +kernel
theorem end22 : void state167 = true := by decide +kernel
theorem end23 : void state170 = true := by decide +kernel
theorem end24 : void state181 = true := by decide +kernel
theorem end25 : void state188 = true := by decide +kernel
theorem end26 : void state190 = true := by decide +kernel
theorem end27 : void state197 = true := by decide +kernel
theorem end28 : void state199 = true := by decide +kernel
theorem end29 : void state204 = true := by decide +kernel
theorem end30 : void state211 = true := by decide +kernel
theorem end31 : void state214 = true := by decide +kernel
theorem end32 : void state226 = true := by decide +kernel
theorem end33 : void state231 = true := by decide +kernel
theorem end34 : void state240 = true := by decide +kernel
theorem end35 : void state242 = true := by decide +kernel
theorem end36 : void state256 = true := by decide +kernel
theorem end37 : void state259 = true := by decide +kernel
theorem end38 : void state267 = true := by decide +kernel
theorem end39 : void state270 = true := by decide +kernel
theorem end40 : void state275 = true := by decide +kernel
theorem end41 : void state277 = true := by decide +kernel
theorem tree : Tree 17 25 edges 9 2000 state0 :=
  .step _ step0 <| .split 12 (-77211612)
  (.step _ step1 <| .step _ step2 <| .step _ step3 <| .split 32 (73397636)
   (.step _ step4 <| .step _ step5 <| .step _ step6 <| .step _ step7 <| .step _ step8 <| .dead end0)
   (.step _ step9 <| .step _ step10 <| .step _ step11 <| .split 41 (126997631)
    (.step _ step12 <| .step _ step13 <| .step _ step14 <| .split 38 (-66045538)
     (.step _ step15 <| .step _ step16 <| .step _ step17 <| .step _ step18 <| .dead end1)
     (.step _ step19 <| .step _ step20 <| .step _ step21 <| .step _ step22 <| .step _ step23 <| .dead end2))
    (.step _ step24 <| .step _ step25 <| .step _ step26 <| .split 38 (-66045538)
     (.step _ step27 <| .step _ step28 <| .step _ step29 <| .step _ step30 <| .step _ step31 <| .step _ step32 <| .dead end3)
     (.step _ step33 <| .step _ step34 <| .step _ step35 <| .split 39 (63928250)
      (.step _ step36 <| .step _ step37 <| .step _ step38 <| .split 41 (235320046)
       (.step _ step39 <| .step _ step40 <| .step _ step41 <| .dead end4)
       (.step _ step42 <| .step _ step43 <| .step _ step44 <| .split 41 (288304749)
        (.step _ step45 <| .step _ step46 <| .dead end5)
        (.step _ step47 <| .step _ step48 <| .step _ step49 <| .dead end6)))
      (.step _ step50 <| .step _ step51 <| .step _ step52 <| .split 12 (-199667080)
       (.step _ step53 <| .step _ step54 <| .step _ step55 <| .split 32 (171935029)
        (.step _ step56 <| .step _ step57 <| .step _ step58 <| .step _ step59 <| .dead end7)
        (.step _ step60 <| .step _ step61 <| .step _ step62 <| .split 41 (260408725)
         (.step _ step63 <| .step _ step64 <| .step _ step65 <| .step _ step66 <| .step _ step67 <| .dead end8)
         (.step _ step68 <| .step _ step69 <| .step _ step70 <| .split 38 (12600843)
          (.step _ step71 <| .step _ step72 <| .step _ step73 <| .split 39 (111563063)
           (.step _ step74 <| .dead end9)
           (.step _ step75 <| .step _ step76 <| .dead end10))
          (.step _ step77 <| .step _ step78 <| .step _ step79 <| .split 39 (119202505)
           (.step _ step80 <| .step _ step81 <| .step _ step82 <| .split 32 (221203725)
            (.step _ step83 <| .step _ step84 <| .dead end11)
            (.step _ step85 <| .step _ step86 <| .step _ step87 <| .dead end12))
           (.step _ step88 <| .step _ step89 <| .step _ step90 <| .step _ step91 <| .step _ step92 <| .step _ step93 <| .dead end13)))))
       (.step _ step94 <| .step _ step95 <| .step _ step96 <| .split 38 (12600843)
        (.step _ step97 <| .step _ step98 <| .step _ step99 <| .dead end14)
        (.step _ step100 <| .step _ step101 <| .dead end15)))))))
  (.step _ step102 <| .step _ step103 <| .step _ step104 <| .split 41 (88069368)
   (.step _ step105 <| .step _ step106 <| .step _ step107 <| .split 32 (51699097)
    (.step _ step108 <| .step _ step109 <| .step _ step110 <| .split 12 (45243857)
     (.step _ step111 <| .step _ step112 <| .step _ step113 <| .step _ step114 <| .step _ step115 <| .step _ step116 <| .step _ step117 <| .step _ step118 <| .near end16)
     (.step _ step119 <| .step _ step120 <| .step _ step121 <| .split 38 (-61045785)
      (.step _ step122 <| .step _ step123 <| .step _ step124 <| .dead end17)
      (.step _ step125 <| .step _ step126 <| .step _ step127 <| .dead end18)))
    (.step _ step128 <| .step _ step129 <| .step _ step130 <| .split 41 (-35986251)
     (.step _ step131 <| .step _ step132 <| .step _ step133 <| .split 38 (-84247869)
      (.step _ step134 <| .step _ step135 <| .step _ step136 <| .step _ step137 <| .step _ step138 <| .dead end19)
      (.step _ step139 <| .step _ step140 <| .step _ step141 <| .dead end20))
     (.step _ step142 <| .step _ step143 <| .step _ step144 <| .split 38 (-66045538)
      (.step _ step145 <| .step _ step146 <| .step _ step147 <| .split 12 (45243857)
       (.step _ step148 <| .step _ step149 <| .step _ step150 <| .split 32 (161085759)
        (.step _ step151 <| .step _ step152 <| .step _ step153 <| .step _ step154 <| .step _ step155 <| .split 39 (111814314)
         (.step _ step156 <| .step _ step157 <| .step _ step158 <| .step _ step159 <| .split 38 (-87401452)
          (.step _ step160 <| .step _ step161 <| .step _ step162 <| .step _ step163 <| .split 37 (-97048316)
           (.step _ step164 <| .step _ step165 <| .dead end21)
           (.step _ step166 <| .dead end22))
          (.step _ step167 <| .step _ step168 <| .step _ step169 <| .dead end23))
         (.step _ step170 <| .step _ step171 <| .step _ step172 <| .step _ step173 <| .step _ step174 <| .split 38 (-119104226)
          (.step _ step175 <| .step _ step176 <| .step _ step177 <| .split 39 (128139330)
           (.step _ step178 <| .step _ step179 <| .step _ step180 <| .dead end24)
           (.step _ step181 <| .step _ step182 <| .step _ step183 <| .step _ step184 <| .step _ step185 <| .split 37 (-126234972)
            (.step _ step186 <| .step _ step187 <| .dead end25)
            (.step _ step188 <| .step _ step189 <| .dead end26)))
          (.step _ step190 <| .step _ step191 <| .step _ step192 <| .step _ step193 <| .step _ step194 <| .split 37 (-113402558)
           (.step _ step195 <| .step _ step196 <| .dead end27)
           (.step _ step197 <| .step _ step198 <| .dead end28))))
        (.step _ step199 <| .step _ step200 <| .step _ step201 <| .step _ step202 <| .step _ step203 <| .dead end29))
       (.step _ step204 <| .step _ step205 <| .step _ step206 <| .split 32 (161085759)
        (.step _ step207 <| .step _ step208 <| .step _ step209 <| .step _ step210 <| .dead end30)
        (.step _ step211 <| .step _ step212 <| .step _ step213 <| .dead end31)))
      (.step _ step214 <| .step _ step215 <| .step _ step216 <| .split 12 (45243857)
       (.step _ step217 <| .step _ step218 <| .step _ step219 <| .step _ step220 <| .step _ step221 <| .step _ step222 <| .step _ step223 <| .step _ step224 <| .step _ step225 <| .dead end32)
       (.step _ step226 <| .step _ step227 <| .step _ step228 <| .step _ step229 <| .step _ step230 <| .dead end33)))))
   (.step _ step231 <| .step _ step232 <| .step _ step233 <| .split 32 (51699097)
    (.step _ step234 <| .step _ step235 <| .step _ step236 <| .split 12 (45243857)
     (.step _ step237 <| .step _ step238 <| .step _ step239 <| .dead end34)
     (.step _ step240 <| .step _ step241 <| .dead end35))
    (.step _ step242 <| .step _ step243 <| .step _ step244 <| .split 41 (215855914)
     (.step _ step245 <| .step _ step246 <| .step _ step247 <| .split 38 (-66045538)
      (.step _ step248 <| .step _ step249 <| .step _ step250 <| .split 12 (45243857)
       (.step _ step251 <| .step _ step252 <| .step _ step253 <| .step _ step254 <| .step _ step255 <| .dead end36)
       (.step _ step256 <| .step _ step257 <| .step _ step258 <| .dead end37))
      (.step _ step259 <| .step _ step260 <| .step _ step261 <| .split 12 (45243857)
       (.step _ step262 <| .step _ step263 <| .step _ step264 <| .step _ step265 <| .step _ step266 <| .dead end38)
       (.step _ step267 <| .step _ step268 <| .step _ step269 <| .dead end39)))
     (.step _ step270 <| .step _ step271 <| .step _ step272 <| .split 32 (161085759)
      (.step _ step273 <| .step _ step274 <| .dead end40)
      (.step _ step275 <| .step _ step276 <| .dead end41)))))
theorem wide2 : ok2 17 inst acute = true := by decide +kernel
theorem wide3 : ok3 17 inst acute = true := by decide +kernel
theorem places : placesOk 17 edges inst.E = true := by decide +kernel
theorem start : rgOk inst 100000 816789630879239 (10 ^ 15) region (reps edges) state0 = true := by decide +kernel
theorem inn : rgIn inst 100000 816789630879239 (10 ^ 15) region = true := by decide +kernel
end Reg2

/-- **All sets of 17 lines in the region are congruent to the best configuration.** -/
theorem IsX.region2 {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : ∀ Z : Fin 17 → V, SepL c Z → NearR Reg2.region 100000 V2.faces prod (lift V2.h34 Z) → CongruentL Z X :=
  RefL.region (D := Reg2.inst) r rfl Reg2.wide2 Reg2.wide3 (by decide +kernel) Reg2.places (by norm_num) Reg2.inn Reg2.start (by norm_num) Reg2.tree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    r.local_unique2 (by norm_num)
end L17
#print axioms L17.IsX.region2
