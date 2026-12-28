import L17.RegInst1
import L17.Loc
import L17.RegK1_0
import L17.RegK1_1
import L17.RegK1_2
import L17.RegK1_3
import L17.RegK1_4
import L17.RegK1_5
import L17.RegK1_6
import L17.RegK1_7
import L17.RegK1_8
import L17.RegK1_9
import L17.RegK1_10
import L17.RegK1_11
import L17.RegK1_12
import L17.RegK1_13
import L17.RegK1_14
import L17.RegK1_15
import L17.RegK1_16
import L17.RegK1_17
import L17.RegK1_18
import L17.RegK1_19
import L17.RegK1_20
import L17.RegK1_21
import L17.RegK1_22
import L17.RegK1_23
import L17.RegK1_24
import L17.RegK1_25
import L17.RegK1_26
import L17.RegK1_27
import L17.RegK1_28
import L17.RegK1_29
import L17.RegK1_30
import L17.RegK1_31
import L17.RegK1_32
import L17.RegK1_33
import L17.RegK1_34
import L17.RegK1_35
import L17.RegK1_36
import L17.RegK1_37
import L17.RegK1_38
import L17.RegK1_39
import L17.RegK1_40
import L17.RegK1_41
import L17.RegK1_42
import L17.RegK1_43
import L17.RegK1_44
import L17.RegK1_45
import L17.RegK1_46

/-! # 17 lines: all lines in a region around the best configuration are congruent to it

A tree of 278 passes with 6646 rows leads from the region into the neighbourhood `9/2000` of `L17/Loc.lean`; branches with an empty interval are impossible. -/

noncomputable section
namespace L17
open Tammes Lines Tammes.Loc.K Lines.LocK
open scoped RealInnerProductSpace

namespace Reg1
theorem end0 : void state9 = true := by decide +kernel
theorem end1 : void state11 = true := by decide +kernel
theorem end2 : void state21 = true := by decide +kernel
theorem end3 : void state26 = true := by decide +kernel
theorem end4 : void state35 = true := by decide +kernel
theorem end5 : void state44 = true := by decide +kernel
theorem end6 : void state49 = true := by decide +kernel
theorem end7 : void state52 = true := by decide +kernel
theorem end8 : void state61 = true := by decide +kernel
theorem end9 : void state69 = true := by decide +kernel
theorem end10 : void state76 = true := by decide +kernel
theorem end11 : void state78 = true := by decide +kernel
theorem end12 : void state86 = true := by decide +kernel
theorem end13 : void state89 = true := by decide +kernel
theorem end14 : void state94 = true := by decide +kernel
theorem end15 : void state100 = true := by decide +kernel
theorem end16 : void state102 = true := by decide +kernel
theorem end17 : finB 9 2000 state119 = true := by decide +kernel
theorem end18 : void state125 = true := by decide +kernel
theorem end19 : void state128 = true := by decide +kernel
theorem end20 : void state139 = true := by decide +kernel
theorem end21 : void state144 = true := by decide +kernel
theorem end22 : void state168 = true := by decide +kernel
theorem end23 : void state169 = true := by decide +kernel
theorem end24 : void state172 = true := by decide +kernel
theorem end25 : void state184 = true := by decide +kernel
theorem end26 : void state191 = true := by decide +kernel
theorem end27 : void state193 = true := by decide +kernel
theorem end28 : void state200 = true := by decide +kernel
theorem end29 : void state202 = true := by decide +kernel
theorem end30 : void state207 = true := by decide +kernel
theorem end31 : void state214 = true := by decide +kernel
theorem end32 : void state218 = true := by decide +kernel
theorem end33 : void state230 = true := by decide +kernel
theorem end34 : void state235 = true := by decide +kernel
theorem end35 : void state244 = true := by decide +kernel
theorem end36 : void state246 = true := by decide +kernel
theorem end37 : void state259 = true := by decide +kernel
theorem end38 : void state262 = true := by decide +kernel
theorem end39 : void state270 = true := by decide +kernel
theorem end40 : void state273 = true := by decide +kernel
theorem end41 : void state278 = true := by decide +kernel
theorem tree : Tree 17 25 edges 9 2000 state0 :=
  .step _ step0 <| .split 12 (-77211612)
  (.step _ step1 <| .step _ step2 <| .step _ step3 <| .split 32 (71237061)
   (.step _ step4 <| .step _ step5 <| .step _ step6 <| .split 41 (160953969)
    (.step _ step7 <| .step _ step8 <| .dead end0)
    (.step _ step9 <| .step _ step10 <| .dead end1))
   (.step _ step11 <| .step _ step12 <| .step _ step13 <| .split 41 (132748931)
    (.step _ step14 <| .step _ step15 <| .step _ step16 <| .split 38 (-66045538)
     (.step _ step17 <| .step _ step18 <| .step _ step19 <| .step _ step20 <| .dead end2)
     (.step _ step21 <| .step _ step22 <| .step _ step23 <| .step _ step24 <| .step _ step25 <| .dead end3))
    (.step _ step26 <| .step _ step27 <| .step _ step28 <| .split 38 (-66045538)
     (.step _ step29 <| .step _ step30 <| .step _ step31 <| .step _ step32 <| .step _ step33 <| .step _ step34 <| .dead end4)
     (.step _ step35 <| .step _ step36 <| .step _ step37 <| .split 39 (65015331)
      (.step _ step38 <| .step _ step39 <| .step _ step40 <| .split 41 (238195696)
       (.step _ step41 <| .step _ step42 <| .step _ step43 <| .dead end5)
       (.step _ step44 <| .step _ step45 <| .step _ step46 <| .split 41 (290330448)
        (.step _ step47 <| .step _ step48 <| .dead end6)
        (.step _ step49 <| .step _ step50 <| .step _ step51 <| .dead end7)))
      (.step _ step52 <| .step _ step53 <| .step _ step54 <| .split 12 (-199667080)
       (.step _ step55 <| .step _ step56 <| .step _ step57 <| .split 32 (170854742)
        (.step _ step58 <| .step _ step59 <| .step _ step60 <| .dead end8)
        (.step _ step61 <| .step _ step62 <| .step _ step63 <| .split 41 (260370301)
         (.step _ step64 <| .step _ step65 <| .step _ step66 <| .step _ step67 <| .step _ step68 <| .dead end9)
         (.step _ step69 <| .step _ step70 <| .step _ step71 <| .split 38 (12600843)
          (.step _ step72 <| .step _ step73 <| .step _ step74 <| .split 39 (111824982)
           (.step _ step75 <| .dead end10)
           (.step _ step76 <| .step _ step77 <| .dead end11))
          (.step _ step78 <| .step _ step79 <| .step _ step80 <| .split 39 (119746045)
           (.step _ step81 <| .step _ step82 <| .step _ step83 <| .split 32 (220663582)
            (.step _ step84 <| .step _ step85 <| .dead end12)
            (.step _ step86 <| .step _ step87 <| .step _ step88 <| .dead end13))
           (.step _ step89 <| .step _ step90 <| .step _ step91 <| .step _ step92 <| .step _ step93 <| .dead end14)))))
       (.step _ step94 <| .step _ step95 <| .step _ step96 <| .split 38 (12600843)
        (.step _ step97 <| .step _ step98 <| .step _ step99 <| .dead end15)
        (.step _ step100 <| .step _ step101 <| .dead end16)))))))
  (.step _ step102 <| .step _ step103 <| .step _ step104 <| .split 41 (88069368)
   (.step _ step105 <| .step _ step106 <| .step _ step107 <| .split 32 (51699097)
    (.step _ step108 <| .step _ step109 <| .step _ step110 <| .split 12 (45243857)
     (.step _ step111 <| .step _ step112 <| .step _ step113 <| .step _ step114 <| .step _ step115 <| .step _ step116 <| .step _ step117 <| .step _ step118 <| .near end17)
     (.step _ step119 <| .step _ step120 <| .step _ step121 <| .split 38 (-57465334)
      (.step _ step122 <| .step _ step123 <| .step _ step124 <| .dead end18)
      (.step _ step125 <| .step _ step126 <| .step _ step127 <| .dead end19)))
    (.step _ step128 <| .step _ step129 <| .step _ step130 <| .split 41 (-36161420)
     (.step _ step131 <| .step _ step132 <| .step _ step133 <| .split 12 (45243857)
      (.step _ step134 <| .step _ step135 <| .step _ step136 <| .step _ step137 <| .step _ step138 <| .dead end20)
      (.step _ step139 <| .step _ step140 <| .step _ step141 <| .step _ step142 <| .step _ step143 <| .dead end21))
     (.step _ step144 <| .step _ step145 <| .step _ step146 <| .split 38 (-66045538)
      (.step _ step147 <| .step _ step148 <| .step _ step149 <| .split 12 (45243857)
       (.step _ step150 <| .step _ step151 <| .step _ step152 <| .split 32 (161085759)
        (.step _ step153 <| .step _ step154 <| .step _ step155 <| .step _ step156 <| .step _ step157 <| .split 39 (111931914)
         (.step _ step158 <| .step _ step159 <| .step _ step160 <| .step _ step161 <| .split 38 (-87511449)
          (.step _ step162 <| .step _ step163 <| .step _ step164 <| .step _ step165 <| .split 37 (-97164741)
           (.step _ step166 <| .step _ step167 <| .dead end22)
           (.step _ step168 <| .dead end23))
          (.step _ step169 <| .step _ step170 <| .step _ step171 <| .dead end24))
         (.step _ step172 <| .step _ step173 <| .step _ step174 <| .step _ step175 <| .step _ step176 <| .split 38 (-119235912)
          (.step _ step177 <| .step _ step178 <| .step _ step179 <| .step _ step180 <| .split 39 (128147129)
           (.step _ step181 <| .step _ step182 <| .step _ step183 <| .dead end25)
           (.step _ step184 <| .step _ step185 <| .step _ step186 <| .step _ step187 <| .step _ step188 <| .split 37 (-126246326)
            (.step _ step189 <| .step _ step190 <| .dead end26)
            (.step _ step191 <| .step _ step192 <| .dead end27)))
          (.step _ step193 <| .step _ step194 <| .step _ step195 <| .step _ step196 <| .step _ step197 <| .split 37 (-113526446)
           (.step _ step198 <| .step _ step199 <| .dead end28)
           (.step _ step200 <| .step _ step201 <| .dead end29))))
        (.step _ step202 <| .step _ step203 <| .step _ step204 <| .step _ step205 <| .step _ step206 <| .dead end30))
       (.step _ step207 <| .step _ step208 <| .step _ step209 <| .split 32 (161085759)
        (.step _ step210 <| .step _ step211 <| .step _ step212 <| .step _ step213 <| .dead end31)
        (.step _ step214 <| .step _ step215 <| .step _ step216 <| .step _ step217 <| .dead end32)))
      (.step _ step218 <| .step _ step219 <| .step _ step220 <| .split 12 (45243857)
       (.step _ step221 <| .step _ step222 <| .step _ step223 <| .step _ step224 <| .step _ step225 <| .step _ step226 <| .step _ step227 <| .step _ step228 <| .step _ step229 <| .dead end33)
       (.step _ step230 <| .step _ step231 <| .step _ step232 <| .step _ step233 <| .step _ step234 <| .dead end34)))))
   (.step _ step235 <| .step _ step236 <| .step _ step237 <| .split 32 (51699097)
    (.step _ step238 <| .step _ step239 <| .step _ step240 <| .split 12 (45243857)
     (.step _ step241 <| .step _ step242 <| .step _ step243 <| .dead end35)
     (.step _ step244 <| .step _ step245 <| .dead end36))
    (.step _ step246 <| .step _ step247 <| .step _ step248 <| .split 41 (215855914)
     (.step _ step249 <| .step _ step250 <| .step _ step251 <| .split 38 (-66045538)
      (.step _ step252 <| .step _ step253 <| .step _ step254 <| .split 12 (45243857)
       (.step _ step255 <| .step _ step256 <| .step _ step257 <| .step _ step258 <| .dead end37)
       (.step _ step259 <| .step _ step260 <| .step _ step261 <| .dead end38))
      (.step _ step262 <| .step _ step263 <| .step _ step264 <| .split 12 (45243857)
       (.step _ step265 <| .step _ step266 <| .step _ step267 <| .step _ step268 <| .step _ step269 <| .dead end39)
       (.step _ step270 <| .step _ step271 <| .step _ step272 <| .dead end40)))
     (.step _ step273 <| .step _ step274 <| .step _ step275 <| .step _ step276 <| .step _ step277 <| .dead end41))))
theorem wide2 : ok2 17 inst acute = true := by decide +kernel
theorem wide3 : ok3 17 inst acute = true := by decide +kernel
theorem places : placesOk 17 edges inst.E = true := by decide +kernel
theorem start : rgOk inst 100000 816789630879239 (10 ^ 15) region (reps edges) state0 = true := by decide +kernel
theorem inn : rgIn inst 100000 816789630879239 (10 ^ 15) region = true := by decide +kernel
end Reg1

/-- **All sets of 17 lines in the region are congruent to the best configuration.** -/
theorem IsX.region1 {c : ℝ} {X : Fin 17 → V} (r : IsX c X) : ∀ Z : Fin 17 → V, SepL c Z → NearR Reg1.region 100000 V1.faces prod (lift V1.h34 Z) → CongruentL Z X :=
  RefL.region (D := Reg1.inst) r rfl Reg1.wide2 Reg1.wide3 (by decide +kernel) Reg1.places (by norm_num) Reg1.inn Reg1.start (by norm_num) Reg1.tree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    r.local_unique1 (by norm_num)
end L17
#print axioms L17.IsX.region1
