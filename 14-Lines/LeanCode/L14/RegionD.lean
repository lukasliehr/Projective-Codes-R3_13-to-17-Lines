import L14.RegInstD
import L14.Loc
import L14.RegKD_0
import L14.RegKD_1
import L14.RegKD_2
import L14.RegKD_3
import L14.RegKD_4
import L14.RegKD_5
import L14.RegKD_6
import L14.RegKD_7
import L14.RegKD_8
import L14.RegKD_9
import L14.RegKD_10
import L14.RegKD_11

/-! # 14 lines: all lines in a region around the best configuration are congruent to it

A tree of 356 passes with 8185 rows leads from the region into the neighbourhood `61/40000` of `L14/Loc.lean`; branches with an empty interval are impossible. -/

noncomputable section
namespace L14
open Tammes Lines Tammes.Loc.K Lines.LocK
open scoped RealInnerProductSpace

namespace RegD
theorem end0 : void state17 = true := by decide +kernel
theorem end1 : void state29 = true := by decide +kernel
theorem end2 : void state31 = true := by decide +kernel
theorem end3 : void state41 = true := by decide +kernel
theorem end4 : void state44 = true := by decide +kernel
theorem end5 : void state69 = true := by decide +kernel
theorem end6 : void state76 = true := by decide +kernel
theorem end7 : void state89 = true := by decide +kernel
theorem end8 : void state93 = true := by decide +kernel
theorem end9 : void state99 = true := by decide +kernel
theorem end10 : void state117 = true := by decide +kernel
theorem end11 : void state122 = true := by decide +kernel
theorem end12 : void state129 = true := by decide +kernel
theorem end13 : void state134 = true := by decide +kernel
theorem end14 : void state156 = true := by decide +kernel
theorem end15 : void state171 = true := by decide +kernel
theorem end16 : void state175 = true := by decide +kernel
theorem end17 : void state178 = true := by decide +kernel
theorem end18 : void state183 = true := by decide +kernel
theorem end19 : void state213 = true := by decide +kernel
theorem end20 : void state216 = true := by decide +kernel
theorem end21 : void state230 = true := by decide +kernel
theorem end22 : void state232 = true := by decide +kernel
theorem end23 : void state239 = true := by decide +kernel
theorem end24 : void state245 = true := by decide +kernel
theorem end25 : void state268 = true := by decide +kernel
theorem end26 : void state270 = true := by decide +kernel
theorem end27 : void state277 = true := by decide +kernel
theorem end28 : void state286 = true := by decide +kernel
theorem end29 : void state294 = true := by decide +kernel
theorem end30 : void state296 = true := by decide +kernel
theorem end31 : void state308 = true := by decide +kernel
theorem end32 : void state310 = true := by decide +kernel
theorem end33 : void state313 = true := by decide +kernel
theorem end34 : void state330 = true := by decide +kernel
theorem end35 : void state338 = true := by decide +kernel
theorem end36 : void state340 = true := by decide +kernel
theorem end37 : void state344 = true := by decide +kernel
theorem end38 : void state353 = true := by decide +kernel
theorem end39 : void state356 = true := by decide +kernel
theorem tree : Tree 14 25 edges 61 40000 state0 :=
  .split 37 (83751862)
  (.split 24 (42520176)
   (.step _ step0 <| .step _ step1 <| .step _ step2 <| .step _ step3 <| .step _ step4 <| .step _ step5 <| .step _ step6 <| .step _ step7 <| .step _ step8 <| .split 32 (15128389)
    (.step _ step9 <| .step _ step10 <| .step _ step11 <| .step _ step12 <| .step _ step13 <| .split 19 (44784369)
     (.step _ step14 <| .step _ step15 <| .step _ step16 <| .dead end0)
     (.step _ step17 <| .step _ step18 <| .step _ step19 <| .step _ step20 <| .step _ step21 <| .step _ step22 <| .split 31 (-53001223)
      (.step _ step23 <| .step _ step24 <| .step _ step25 <| .step _ step26 <| .step _ step27 <| .step _ step28 <| .dead end1)
      (.step _ step29 <| .step _ step30 <| .dead end2)))
    (.step _ step31 <| .step _ step32 <| .step _ step33 <| .step _ step34 <| .step _ step35 <| .step _ step36 <| .split 31 (-56829113)
     (.step _ step37 <| .step _ step38 <| .step _ step39 <| .step _ step40 <| .dead end3)
     (.step _ step41 <| .step _ step42 <| .step _ step43 <| .dead end4)))
   (.step _ step44 <| .step _ step45 <| .step _ step46 <| .step _ step47 <| .step _ step48 <| .step _ step49 <| .step _ step50 <| .step _ step51 <| .step _ step52 <| .step _ step53 <| .step _ step54 <| .split 31 (-45469844)
    (.step _ step55 <| .step _ step56 <| .step _ step57 <| .step _ step58 <| .step _ step59 <| .step _ step60 <| .split 33 (30243905)
     (.step _ step61 <| .step _ step62 <| .step _ step63 <| .step _ step64 <| .step _ step65 <| .step _ step66 <| .step _ step67 <| .step _ step68 <| .dead end5)
     (.step _ step69 <| .step _ step70 <| .step _ step71 <| .step _ step72 <| .step _ step73 <| .step _ step74 <| .step _ step75 <| .dead end6))
    (.step _ step76 <| .step _ step77 <| .step _ step78 <| .step _ step79 <| .step _ step80 <| .step _ step81 <| .split 24 (87087100)
     (.step _ step82 <| .step _ step83 <| .step _ step84 <| .step _ step85 <| .step _ step86 <| .split 19 (40516095)
      (.step _ step87 <| .step _ step88 <| .dead end7)
      (.step _ step89 <| .step _ step90 <| .step _ step91 <| .step _ step92 <| .dead end8))
     (.step _ step93 <| .step _ step94 <| .step _ step95 <| .step _ step96 <| .step _ step97 <| .step _ step98 <| .dead end9))))
  (.split 24 (42520176)
   (.step _ step99 <| .step _ step100 <| .step _ step101 <| .step _ step102 <| .step _ step103 <| .step _ step104 <| .step _ step105 <| .split 32 (16122057)
    (.step _ step106 <| .step _ step107 <| .step _ step108 <| .step _ step109 <| .split 31 (-50871826)
     (.step _ step110 <| .step _ step111 <| .step _ step112 <| .step _ step113 <| .split 19 (76536582)
      (.step _ step114 <| .step _ step115 <| .step _ step116 <| .dead end10)
      (.step _ step117 <| .step _ step118 <| .step _ step119 <| .split 33 (59462262)
       (.step _ step120 <| .step _ step121 <| .dead end11)
       (.step _ step122 <| .step _ step123 <| .step _ step124 <| .split 10 (-60744290)
        (.step _ step125 <| .step _ step126 <| .step _ step127 <| .step _ step128 <| .dead end12)
        (.step _ step129 <| .step _ step130 <| .step _ step131 <| .step _ step132 <| .step _ step133 <| .dead end13))))
     (.step _ step134 <| .step _ step135 <| .step _ step136 <| .step _ step137 <| .step _ step138 <| .step _ step139 <| .step _ step140 <| .step _ step141 <| .step _ step142 <| .step _ step143 <| .step _ step144 <| .step _ step145 <| .step _ step146 <| .step _ step147 <| .step _ step148 <| .step _ step149 <| .step _ step150 <| .step _ step151 <| .step _ step152 <| .step _ step153 <| .step _ step154 <| .step _ step155 <| .dead end14))
    (.step _ step156 <| .step _ step157 <| .step _ step158 <| .step _ step159 <| .step _ step160 <| .split 31 (-65295252)
     (.step _ step161 <| .step _ step162 <| .step _ step163 <| .step _ step164 <| .split 33 (-1335926)
      (.step _ step165 <| .step _ step166 <| .step _ step167 <| .split 17 (-41172000)
       (.step _ step168 <| .step _ step169 <| .step _ step170 <| .dead end15)
       (.step _ step171 <| .step _ step172 <| .step _ step173 <| .step _ step174 <| .dead end16))
      (.step _ step175 <| .step _ step176 <| .step _ step177 <| .dead end17))
     (.step _ step178 <| .step _ step179 <| .step _ step180 <| .step _ step181 <| .step _ step182 <| .dead end18)))
   (.step _ step183 <| .step _ step184 <| .step _ step185 <| .step _ step186 <| .step _ step187 <| .step _ step188 <| .step _ step189 <| .step _ step190 <| .step _ step191 <| .step _ step192 <| .split 19 (44568363)
    (.step _ step193 <| .step _ step194 <| .step _ step195 <| .step _ step196 <| .step _ step197 <| .step _ step198 <| .step _ step199 <| .split 25 (-90219616)
     (.step _ step200 <| .step _ step201 <| .step _ step202 <| .split 19 (20788430)
      (.step _ step203 <| .step _ step204 <| .step _ step205 <| .step _ step206 <| .split 25 (-117677078)
       (.step _ step207 <| .step _ step208 <| .step _ step209 <| .step _ step210 <| .step _ step211 <| .step _ step212 <| .dead end19)
       (.step _ step213 <| .step _ step214 <| .step _ step215 <| .dead end20))
      (.step _ step216 <| .step _ step217 <| .step _ step218 <| .step _ step219 <| .step _ step220 <| .split 7 (-23867805)
       (.step _ step221 <| .step _ step222 <| .step _ step223 <| .step _ step224 <| .step _ step225 <| .step _ step226 <| .step _ step227 <| .split 32 (2150260)
        (.step _ step228 <| .step _ step229 <| .dead end21)
        (.step _ step230 <| .step _ step231 <| .dead end22))
       (.step _ step232 <| .step _ step233 <| .step _ step234 <| .step _ step235 <| .step _ step236 <| .step _ step237 <| .step _ step238 <| .dead end23)))
     (.step _ step239 <| .step _ step240 <| .step _ step241 <| .step _ step242 <| .step _ step243 <| .step _ step244 <| .dead end24))
    (.step _ step245 <| .step _ step246 <| .step _ step247 <| .step _ step248 <| .step _ step249 <| .split 32 (19606989)
     (.step _ step250 <| .step _ step251 <| .step _ step252 <| .step _ step253 <| .split 31 (-53647805)
      (.step _ step254 <| .step _ step255 <| .step _ step256 <| .step _ step257 <| .split 19 (77558891)
       (.step _ step258 <| .step _ step259 <| .step _ step260 <| .step _ step261 <| .step _ step262 <| .step _ step263 <| .split 32 (-12161634)
        (.step _ step264 <| .step _ step265 <| .step _ step266 <| .step _ step267 <| .dead end25)
        (.step _ step268 <| .step _ step269 <| .dead end26))
       (.step _ step270 <| .step _ step271 <| .step _ step272 <| .step _ step273 <| .split 33 (59169195)
        (.step _ step274 <| .step _ step275 <| .step _ step276 <| .dead end27)
        (.step _ step277 <| .step _ step278 <| .step _ step279 <| .split 10 (-61363524)
         (.step _ step280 <| .step _ step281 <| .step _ step282 <| .step _ step283 <| .step _ step284 <| .step _ step285 <| .dead end28)
         (.step _ step286 <| .step _ step287 <| .step _ step288 <| .step _ step289 <| .step _ step290 <| .step _ step291 <| .split 31 (-77208010)
          (.step _ step292 <| .step _ step293 <| .dead end29)
          (.step _ step294 <| .step _ step295 <| .dead end30)))))
      (.step _ step296 <| .step _ step297 <| .step _ step298 <| .step _ step299 <| .step _ step300 <| .split 19 (73010652)
       (.step _ step301 <| .step _ step302 <| .step _ step303 <| .step _ step304 <| .split 25 (-93358706)
        (.step _ step305 <| .step _ step306 <| .step _ step307 <| .dead end31)
        (.step _ step308 <| .step _ step309 <| .dead end32))
       (.step _ step310 <| .step _ step311 <| .step _ step312 <| .dead end33)))
     (.step _ step313 <| .step _ step314 <| .step _ step315 <| .step _ step316 <| .step _ step317 <| .split 31 (-67426941)
      (.step _ step318 <| .step _ step319 <| .step _ step320 <| .step _ step321 <| .split 33 (-1955005)
       (.step _ step322 <| .step _ step323 <| .step _ step324 <| .split 17 (-41032571)
        (.step _ step325 <| .step _ step326 <| .step _ step327 <| .step _ step328 <| .step _ step329 <| .dead end34)
        (.step _ step330 <| .step _ step331 <| .step _ step332 <| .step _ step333 <| .step _ step334 <| .step _ step335 <| .split 31 (-84935621)
         (.step _ step336 <| .step _ step337 <| .dead end35)
         (.step _ step338 <| .step _ step339 <| .dead end36)))
       (.step _ step340 <| .step _ step341 <| .step _ step342 <| .step _ step343 <| .dead end37))
      (.step _ step344 <| .step _ step345 <| .step _ step346 <| .step _ step347 <| .step _ step348 <| .step _ step349 <| .split 24 (71575287)
       (.step _ step350 <| .step _ step351 <| .step _ step352 <| .dead end38)
       (.step _ step353 <| .step _ step354 <| .step _ step355 <| .dead end39))))))
theorem wide2 : ok2 14 inst acute = true := by decide +kernel
theorem wide3 : ok3 14 inst acute = true := by decide +kernel
theorem places : placesOk 14 edges inst.E = true := by decide +kernel
theorem start : rgOk inst 100000 780622192785237 (10 ^ 15) region (reps edges) state0 = true := by decide +kernel
theorem inn : rgIn inst 100000 780622192785237 (10 ^ 15) region = true := by decide +kernel
end RegD

/-- **All sets of 14 lines in the region are congruent to the best configuration.** -/
theorem IsX.regionD {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ Z : Fin 14 → V, SepL c Z → NearR RegD.region 100000 faces prod (lift h28 Z) → CongruentL Z X :=
  RefL.region (D := RegD.inst) r rfl RegD.wide2 RegD.wide3 (by decide +kernel) RegD.places (by norm_num) RegD.inn RegD.start (by norm_num) RegD.tree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    r.local_unique (by norm_num)
end L14
#print axioms L14.IsX.regionD
