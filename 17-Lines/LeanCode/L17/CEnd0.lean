import Lines.CertRegions
import Lines.CertPairPart
import L17.CTab
import L17.Main
import L17.CBest0
import L17.CBest0_1
import L17.CBest0_2
import L17.CBest0_3
import L17.CBest0_4
import L17.CBest0_5
import L17.CBest0_6
import L17.CBest0_7
import L17.CBest0_8
import L17.CBest0_9
import L17.CBest0_10
import L17.CBest0_11
import L17.CBest0_12
import L17.Region0
import L17.Region3

/-! # 17 lines: every realization of the triangulation `V0` is congruent to the best configuration

The tree of boxes in L17/CBest0.lean and L17/CBest0_1.lean to L17/CBest0_12.lean leads from the whole space to 4 boxes. Each of them lies in the region of L17/Region0.lean or L17/Region3.lean:
two of the four triangulations of the hull of the best configuration have the type of `V0`. -/

set_option maxRecDepth 100000
noncomputable section
namespace L17.CEnd0
open Tammes Lines Lines.Pair Lines.LocK
open scoped RealInnerProductSpace

/-- the triangulation `V0.half` as a numeral -/
noncomputable def G0 : ℕ := 120776475546816344919988138776873836049502952200022516052624135442820925130611007538468045285042135680385420295097330190267946612129112175678806306932967197698250903675568256
theorem half0 : triQ 34 17 G0 = V0.half := by decide +kernel
theorem faces0 : full V0.h34 (triQ 34 17 G0) = V0.faces := by rw [half0]; rfl

/-- the triangulation `V3.half` as a numeral -/
noncomputable def G3 : ℕ := 120776475546816344919988138776873836049502952200022516052624135442820925130611007538467922532821034685308025083391210932184802880049876340889595008981604744835952241014833280
theorem half3 : triQ 34 17 G3 = V3.half := by decide +kernel
theorem faces3 : full V3.h34 (triQ 34 17 G3) = V3.faces := by rw [half3]; rfl

/-- the references, with the renumberings from the labels of the tree, and back -/
def refs : List (RefR 34) :=
  [⟨G0, [(7830503157304945598708139411228436990742, 4118093980668391290483106504562203825922), (26730046198747917993877987229036909854, 6838935498785566899481898238241617151504)], [Reg0.region]⟩,
   ⟨G3, [(5786140338775285899646221382838460484112, 12077345565998238932703411222904442657), (2065761169165049291148498286736516911879, 10219131382148507870192861703383517634579)], [Reg3.region]⟩]
/-- the last boxes of the tree -/
noncomputable def Es : List ℕ := [17521050403033016106649019130759952792090628714543395850745705421077135836060720017276079181826718374338888673584961228405273790435564410365925253873421897173511455925778022851122139059881856575848388361697615197874004473127453129246065180946836572668116273252776251435095123558824149725218785319377699619480235370329876666998554520608408704122880, 17521050403033016106649019130759952792090628714543395850745705421077135836060720017276079181826718374338888673584961228405273790435564410365925253107971379883301700152676397648842152320092211814316401821916443138617742085052141230557566377247597597303777841147877218988443702475770100319827294986964860504325451375546097189279626738539919330508800, 13517576023563943917721958987335971997002348557077277601455704085453408887795538113160221830315091141697344546636445033370670915150580262550809370536309965254964211951398181639671694843073481015970326496382298070089547817853032023691152110767260530417698907324056404602423084318178385608617064471158275873803435633571174583318003691705189142466560, 13517576023563943917721958987335971997002348557077277601455704085453408887795538113160221830315091141697344546636445033370670915150580262550809370536309965254961492524874959775400202684646861103463829076679527942098971814979781978901318224595829730684097220935718045248069844608678456614874557584273478918227595763694372112027673844246153851146240]

theorem iso0 : isoQ 17 CBest0.p0.c.M.F G0 7830503157304945598708139411228436990742 4118093980668391290483106504562203825922 = true := by decide +kernel
theorem iso : (refs.all fun A => A.D.all fun d => isoQ 17 CBest0.p0.c.M.F A.G d.1 d.2) = true := by decide +kernel
theorem ends_ok : exitsQ 17 CBest0.p0.c.M.EL refs 100000 816789631 1000000000 (fun i j => Tammes.Loc.K.gr tab i j) Es = true := by decide +kernel

/-- **Every realization of the triangulation `V0` is congruent to the best configuration `X`.** -/
theorem _root_.L17.fin0 (c : ℝ) (X : Fin 17 → V) (r : IsX c X) : SEndL V0.h34 c1 c V0.faces fun Y => CongruentL Y X := by
  have q := CertP.join (n := 17) V0.h34 CBest0.p0 CQ_eq (by unfold c1; norm_num) c1_lt_one (by unfold c1; norm_num) tabs_good (Es := Es) (
    .cons CBest0_1.ch0_0 (by decide +kernel) <|
    .cons CBest0_1.ch1_0 (by decide +kernel) <|
    .cons CBest0_1.ch2_0 (by decide +kernel) <|
    .cons CBest0_1.ch3_0 (by decide +kernel) <|
    .cons CBest0_1.ch4_0 (by decide +kernel) <|
    .cons CBest0_1.ch5_0 (by decide +kernel) <|
    .cons CBest0_2.ch0_0 (by decide +kernel) <|
    .cons CBest0_2.ch1_0 (by decide +kernel) <|
    .cons CBest0_2.ch2_0 (by decide +kernel) <|
    .cons CBest0_2.ch3_0 (by decide +kernel) <|
    .cons CBest0_2.ch4_0 (by decide +kernel) <|
    .cons CBest0_2.ch5_0 (by decide +kernel) <|
    .cons CBest0_3.ch0_0 (by decide +kernel) <|
    .cons CBest0_3.ch1_0 (by decide +kernel) <|
    .cons CBest0_3.ch2_0 (by decide +kernel) <|
    .cons CBest0_3.ch3_0 (by decide +kernel) <|
    .cons CBest0_3.ch4_0 (by decide +kernel) <|
    .cons CBest0_3.ch5_0 (by decide +kernel) <|
    .cons CBest0_4.ch0_0 (by decide +kernel) <|
    .cons CBest0_4.ch1_0 (by decide +kernel) <|
    .cons CBest0_4.ch2_0 (by decide +kernel) <|
    .cons CBest0_4.ch3_0 (by decide +kernel) <|
    .cons CBest0_4.ch4_0 (by decide +kernel) <|
    .cons CBest0_4.ch5_0 (by decide +kernel) <|
    .cons CBest0_5.ch0_0 (by decide +kernel) <|
    .cons CBest0_5.ch1_0 (by decide +kernel) <|
    .cons CBest0_5.ch2_0 (by decide +kernel) <|
    .cons CBest0_5.ch3_0 (by decide +kernel) <|
    .cons CBest0_5.ch4_0 (by decide +kernel) <|
    .cons CBest0_5.ch5_0 (by decide +kernel) <|
    .cons CBest0_6.ch0_0 (by decide +kernel) <|
    .cons CBest0_6.ch1_0 (by decide +kernel) <|
    .cons CBest0_6.ch2_0 (by decide +kernel) <|
    .cons CBest0_6.ch3_0 (by decide +kernel) <|
    .cons CBest0_6.ch4_0 (by decide +kernel) <|
    .cons CBest0_6.ch5_0 (by decide +kernel) <|
    .cons CBest0_7.ch0_0 (by decide +kernel) <|
    .cons CBest0_7.ch1_0 (by decide +kernel) <|
    .cons CBest0_7.ch2_0 (by decide +kernel) <|
    .cons CBest0_7.ch3_0 (by decide +kernel) <|
    .cons CBest0_7.ch4_0 (by decide +kernel) <|
    .cons CBest0_7.ch5_0 (by decide +kernel) <|
    .cons CBest0_8.ch0_0 (by decide +kernel) <|
    .cons CBest0_8.ch1_0 (by decide +kernel) <|
    .cons CBest0_8.ch2_0 (by decide +kernel) <|
    .cons CBest0_8.ch3_0 (by decide +kernel) <|
    .cons CBest0_8.ch4_0 (by decide +kernel) <|
    .cons CBest0_8.ch5_0 (by decide +kernel) <|
    .cons CBest0_9.ch0_0 (by decide +kernel) <|
    .cons CBest0_9.ch1_0 (by decide +kernel) <|
    .cons CBest0_9.ch2_0 (by decide +kernel) <|
    .cons CBest0_9.ch3_0 (by decide +kernel) <|
    .cons CBest0_9.ch4_0 (by decide +kernel) <|
    .cons CBest0_9.ch5_0 (by decide +kernel) <|
    .cons CBest0_10.ch0_0 (by decide +kernel) <|
    .cons CBest0_10.ch1_0 (by decide +kernel) <|
    .cons CBest0_10.ch2_0 (by decide +kernel) <|
    .cons CBest0_10.ch3_0 (by decide +kernel) <|
    .cons CBest0_10.ch4_0 (by decide +kernel) <|
    .cons CBest0_10.ch5_0 (by decide +kernel) <|
    .cons CBest0_11.ch0_0 (by decide +kernel) <|
    .cons CBest0_11.ch1_0 (by decide +kernel) <|
    .cons CBest0_11.ch2_0 (by decide +kernel) <|
    .cons CBest0_11.ch3_0 (by decide +kernel) <|
    .cons CBest0_11.ch4_0 (by decide +kernel) <|
    .cons CBest0_11.ch5_0 (by decide +kernel) <|
    .cons CBest0_12.ch0_0 (by decide +kernel) <|
    .cons CBest0_12.ch1_0 (by decide +kernel) <|
    .cons CBest0_12.ch2_0 (by decide +kernel) <|
    .cons CBest0_12.ch3_0 (by decide +kernel) <|
    .cons CBest0_12.ch4_0 (by decide +kernel) <|
    .cons CBest0_12.ch5_0 (by decide +kernel) <|
    .nil)
    (by decide +kernel)
  have := ends_regions V0.h34 c1_nonneg c1_lt_one q.1 q.2 iso0 iso ends_ok (by unfold c1; norm_num) (by linarith [r.c_nonneg]) r.c_le1 (X := X) (by
    simp only [refs, List.mem_cons, List.not_mem_nil, or_false]
    rintro A (rfl | rfl) B hB
    · rw [List.mem_singleton.mp hB, faces0]; exact r.region0
    · rw [List.mem_singleton.mp hB, faces3]; exact r.region3)
  rwa [faces0] at this
end L17.CEnd0
#print axioms L17.fin0
