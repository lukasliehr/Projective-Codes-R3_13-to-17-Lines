import Lines.CertRegions
import Lines.CertPairPart
import L17.CTab
import L17.Main
import L17.CBest1
import L17.CBest1_1
import L17.CBest1_2
import L17.CBest1_3
import L17.CBest1_4
import L17.CBest1_5
import L17.CBest1_6
import L17.CBest1_7
import L17.CBest1_8
import L17.CBest1_9
import L17.CBest1_10
import L17.CBest1_11
import L17.CBest1_12
import L17.CBest1_13
import L17.CBest1_14
import L17.CBest1_15
import L17.CBest1_16
import L17.CBest1_17
import L17.CBest1_18
import L17.CBest1_19
import L17.CBest1_20
import L17.CBest1_21
import L17.CBest1_22
import L17.CBest1_23
import L17.Region1
import L17.Region2

/-! # 17 lines: every realization of the triangulation `V1` is congruent to the best configuration

The tree of boxes in L17/CBest1.lean and L17/CBest1_1.lean to L17/CBest1_23.lean leads from the whole space to 4 boxes. Each of them lies in the region of L17/Region1.lean or L17/Region2.lean:
two of the four triangulations of the hull of the best configuration have the type of `V1`. -/

set_option maxRecDepth 100000
noncomputable section
namespace L17.CEnd1
open Tammes Lines Lines.Pair Lines.LocK
open scoped RealInnerProductSpace

/-- the triangulation `V1.half` as a numeral -/
noncomputable def G1 : ℕ := 120776475546816344919988138776873836049502952200022516052624135442820925130611007538467922532821034685308025101465981788801875759920961851481004973600415019689110514272665728
theorem half1 : triQ 34 17 G1 = V1.half := by decide +kernel
theorem faces1 : full V1.h34 (triQ 34 17 G1) = V1.faces := by rw [half1]; rfl

/-- the triangulation `V2.half` as a numeral -/
noncomputable def G2 : ℕ := 120776475546816344919988138776873836049502952200022516052624135442820925130611007538468045285042135680380682118820875966509632241031382060622000911246935519014647682159444096
theorem half2 : triQ 34 17 G2 = V2.half := by decide +kernel
theorem faces2 : full V2.h34 (triQ 34 17 G2) = V2.faces := by rw [half2]; rfl

/-- the references, with the renumberings from the labels of the tree, and back -/
def refs : List (RefR 34) :=
  [⟨G1, [(10220517260016678420685000799001639977492, 4797298737436642304437253894783339921927), (5479234036569366522005407336596541545473, 5483206303784378703935362137530770325528)], [Reg1.region]⟩,
   ⟨G2, [(2394053851583576573709378251610220856338, 9538592144159881039071533510982740087053), (7520808692222507868547220534654126922499, 7842471361863769629341578257955862942494)], [Reg2.region]⟩]
/-- the last boxes of the tree -/
noncomputable def Es : List ℕ := [8497816194981843799739169631393779493451356882505248564662964401396110933993728526371009117483823321535648720413131159234515872878633171167007164121755894557560811264837802041261456619750437523110755624625342727920823006320651688966232438497429385250341611399585020031881907059604784308784180849709564750411516661139915843738843373544330335354880, 6108272152292505148487904251685090794788184717054302711187997534327593992779688401252532795743453504978787218497600584030374441494492004344434032418565569509497278118623724613571470419840402983370305328308526060094311495110948677371414498353551956267776831462563840694995348912998686902294959490563790985456601237420321121662292057844363442257920, 3240819301065298766987499008542727551180307242629558251212402610285249890626832430688411005188331682400994711448552715999639516353595995558513851430341985806653810756689494421990150688758848707079334985638068390416886154062193698976542699996926834069426034049774983895845201209966083368428525841096299570379203072491193419049688245460182823178240, 3240819301065298766986993002857244279453121563164971317368069569206373289276742174119665480183337650631311100554229165086354860133673858742845808807057953553776132474450818635035347351972468678597024309386331424243638550008997892708126924391341744914532425278328046638327399074559821531704100808186794152504848444665088035694558776279718899322880]

theorem iso0 : isoQ 17 CBest1.p0.c.M.F G1 10220517260016678420685000799001639977492 4797298737436642304437253894783339921927 = true := by decide +kernel
theorem iso : (refs.all fun A => A.D.all fun d => isoQ 17 CBest1.p0.c.M.F A.G d.1 d.2) = true := by decide +kernel
theorem ends_ok : exitsQ 17 CBest1.p0.c.M.EL refs 100000 816789631 1000000000 (fun i j => Tammes.Loc.K.gr tab i j) Es = true := by decide +kernel

/-- **Every realization of the triangulation `V1` is congruent to the best configuration `X`.** -/
theorem _root_.L17.fin1 (c : ℝ) (X : Fin 17 → V) (r : IsX c X) : SEndL V1.h34 c1 c V1.faces fun Y => CongruentL Y X := by
  have q := CertP.join (n := 17) V1.h34 CBest1.p0 CQ_eq (by unfold c1; norm_num) c1_lt_one (by unfold c1; norm_num) tabs_good (Es := Es) (
    .cons CBest1_1.ch0_0 (by decide +kernel) <|
    .cons CBest1_1.ch1_0 (by decide +kernel) <|
    .cons CBest1_1.ch2_0 (by decide +kernel) <|
    .cons CBest1_1.ch3_0 (by decide +kernel) <|
    .cons CBest1_1.ch4_0 (by decide +kernel) <|
    .cons CBest1_1.ch5_0 (by decide +kernel) <|
    .cons CBest1_2.ch0_0 (by decide +kernel) <|
    .cons CBest1_2.ch1_0 (by decide +kernel) <|
    .cons CBest1_2.ch2_0 (by decide +kernel) <|
    .cons CBest1_2.ch3_0 (by decide +kernel) <|
    .cons CBest1_2.ch4_0 (by decide +kernel) <|
    .cons CBest1_2.ch5_0 (by decide +kernel) <|
    .cons CBest1_3.ch0_0 (by decide +kernel) <|
    .cons CBest1_3.ch1_0 (by decide +kernel) <|
    .cons CBest1_3.ch2_0 (by decide +kernel) <|
    .cons CBest1_3.ch3_0 (by decide +kernel) <|
    .cons CBest1_3.ch4_0 (by decide +kernel) <|
    .cons CBest1_3.ch5_0 (by decide +kernel) <|
    .cons CBest1_3.ch6_0 (by decide +kernel) <|
    .cons CBest1_4.ch0_0 (by decide +kernel) <|
    .cons CBest1_4.ch1_0 (by decide +kernel) <|
    .cons CBest1_4.ch2_0 (by decide +kernel) <|
    .cons CBest1_4.ch3_0 (by decide +kernel) <|
    .cons CBest1_4.ch4_0 (by decide +kernel) <|
    .cons CBest1_4.ch5_0 (by decide +kernel) <|
    .cons CBest1_4.ch6_0 (by decide +kernel) <|
    .cons CBest1_5.ch0_0 (by decide +kernel) <|
    .cons CBest1_5.ch1_0 (by decide +kernel) <|
    .cons CBest1_5.ch2_0 (by decide +kernel) <|
    .cons CBest1_5.ch3_0 (by decide +kernel) <|
    .cons CBest1_5.ch4_0 (by decide +kernel) <|
    .cons CBest1_5.ch5_0 (by decide +kernel) <|
    .cons CBest1_6.ch0_0 (by decide +kernel) <|
    .cons CBest1_6.ch1_0 (by decide +kernel) <|
    .cons CBest1_6.ch2_0 (by decide +kernel) <|
    .cons CBest1_6.ch3_0 (by decide +kernel) <|
    .cons CBest1_6.ch4_0 (by decide +kernel) <|
    .cons CBest1_6.ch5_0 (by decide +kernel) <|
    .cons CBest1_6.ch6_0 (by decide +kernel) <|
    .cons CBest1_7.ch0_0 (by decide +kernel) <|
    .cons CBest1_7.ch1_0 (by decide +kernel) <|
    .cons CBest1_7.ch2_0 (by decide +kernel) <|
    .cons CBest1_7.ch3_0 (by decide +kernel) <|
    .cons CBest1_7.ch4_0 (by decide +kernel) <|
    .cons CBest1_7.ch5_0 (by decide +kernel) <|
    .cons CBest1_7.ch6_0 (by decide +kernel) <|
    .cons CBest1_8.ch0_0 (by decide +kernel) <|
    .cons CBest1_8.ch1_0 (by decide +kernel) <|
    .cons CBest1_8.ch2_0 (by decide +kernel) <|
    .cons CBest1_8.ch3_0 (by decide +kernel) <|
    .cons CBest1_8.ch4_0 (by decide +kernel) <|
    .cons CBest1_8.ch5_0 (by decide +kernel) <|
    .cons CBest1_9.ch0_0 (by decide +kernel) <|
    .cons CBest1_9.ch1_0 (by decide +kernel) <|
    .cons CBest1_9.ch2_0 (by decide +kernel) <|
    .cons CBest1_9.ch3_0 (by decide +kernel) <|
    .cons CBest1_9.ch4_0 (by decide +kernel) <|
    .cons CBest1_9.ch5_0 (by decide +kernel) <|
    .cons CBest1_9.ch6_0 (by decide +kernel) <|
    .cons CBest1_10.ch0_0 (by decide +kernel) <|
    .cons CBest1_10.ch1_0 (by decide +kernel) <|
    .cons CBest1_10.ch2_0 (by decide +kernel) <|
    .cons CBest1_10.ch3_0 (by decide +kernel) <|
    .cons CBest1_10.ch4_0 (by decide +kernel) <|
    .cons CBest1_10.ch5_0 (by decide +kernel) <|
    .cons CBest1_11.ch0_0 (by decide +kernel) <|
    .cons CBest1_11.ch1_0 (by decide +kernel) <|
    .cons CBest1_11.ch2_0 (by decide +kernel) <|
    .cons CBest1_11.ch3_0 (by decide +kernel) <|
    .cons CBest1_11.ch4_0 (by decide +kernel) <|
    .cons CBest1_11.ch5_0 (by decide +kernel) <|
    .cons CBest1_12.ch0_0 (by decide +kernel) <|
    .cons CBest1_12.ch1_0 (by decide +kernel) <|
    .cons CBest1_12.ch2_0 (by decide +kernel) <|
    .cons CBest1_12.ch3_0 (by decide +kernel) <|
    .cons CBest1_12.ch4_0 (by decide +kernel) <|
    .cons CBest1_12.ch5_0 (by decide +kernel) <|
    .cons CBest1_12.ch6_0 (by decide +kernel) <|
    .cons CBest1_13.ch0_0 (by decide +kernel) <|
    .cons CBest1_13.ch1_0 (by decide +kernel) <|
    .cons CBest1_13.ch2_0 (by decide +kernel) <|
    .cons CBest1_13.ch3_0 (by decide +kernel) <|
    .cons CBest1_13.ch4_0 (by decide +kernel) <|
    .cons CBest1_13.ch5_0 (by decide +kernel) <|
    .cons CBest1_13.ch6_0 (by decide +kernel) <|
    .cons CBest1_14.ch0_0 (by decide +kernel) <|
    .cons CBest1_14.ch1_0 (by decide +kernel) <|
    .cons CBest1_14.ch2_0 (by decide +kernel) <|
    .cons CBest1_14.ch3_0 (by decide +kernel) <|
    .cons CBest1_14.ch4_0 (by decide +kernel) <|
    .cons CBest1_14.ch5_0 (by decide +kernel) <|
    .cons CBest1_15.ch0_0 (by decide +kernel) <|
    .cons CBest1_15.ch1_0 (by decide +kernel) <|
    .cons CBest1_15.ch2_0 (by decide +kernel) <|
    .cons CBest1_15.ch3_0 (by decide +kernel) <|
    .cons CBest1_15.ch4_0 (by decide +kernel) <|
    .cons CBest1_15.ch5_0 (by decide +kernel) <|
    .cons CBest1_16.ch0_0 (by decide +kernel) <|
    .cons CBest1_16.ch1_0 (by decide +kernel) <|
    .cons CBest1_16.ch2_0 (by decide +kernel) <|
    .cons CBest1_16.ch3_0 (by decide +kernel) <|
    .cons CBest1_16.ch4_0 (by decide +kernel) <|
    .cons CBest1_16.ch5_0 (by decide +kernel) <|
    .cons CBest1_16.ch6_0 (by decide +kernel) <|
    .cons CBest1_17.ch0_0 (by decide +kernel) <|
    .cons CBest1_17.ch1_0 (by decide +kernel) <|
    .cons CBest1_17.ch2_0 (by decide +kernel) <|
    .cons CBest1_17.ch3_0 (by decide +kernel) <|
    .cons CBest1_17.ch4_0 (by decide +kernel) <|
    .cons CBest1_17.ch5_0 (by decide +kernel) <|
    .cons CBest1_17.ch6_0 (by decide +kernel) <|
    .cons CBest1_18.ch0_0 (by decide +kernel) <|
    .cons CBest1_18.ch1_0 (by decide +kernel) <|
    .cons CBest1_18.ch2_0 (by decide +kernel) <|
    .cons CBest1_18.ch3_0 (by decide +kernel) <|
    .cons CBest1_18.ch4_0 (by decide +kernel) <|
    .cons CBest1_18.ch5_0 (by decide +kernel) <|
    .cons CBest1_18.ch6_0 (by decide +kernel) <|
    .cons CBest1_19.ch0_0 (by decide +kernel) <|
    .cons CBest1_19.ch1_0 (by decide +kernel) <|
    .cons CBest1_19.ch2_0 (by decide +kernel) <|
    .cons CBest1_19.ch3_0 (by decide +kernel) <|
    .cons CBest1_19.ch4_0 (by decide +kernel) <|
    .cons CBest1_19.ch5_0 (by decide +kernel) <|
    .cons CBest1_20.ch0_0 (by decide +kernel) <|
    .cons CBest1_20.ch1_0 (by decide +kernel) <|
    .cons CBest1_20.ch2_0 (by decide +kernel) <|
    .cons CBest1_20.ch3_0 (by decide +kernel) <|
    .cons CBest1_20.ch4_0 (by decide +kernel) <|
    .cons CBest1_20.ch5_0 (by decide +kernel) <|
    .cons CBest1_20.ch6_0 (by decide +kernel) <|
    .cons CBest1_21.ch0_0 (by decide +kernel) <|
    .cons CBest1_21.ch1_0 (by decide +kernel) <|
    .cons CBest1_21.ch2_0 (by decide +kernel) <|
    .cons CBest1_21.ch3_0 (by decide +kernel) <|
    .cons CBest1_21.ch4_0 (by decide +kernel) <|
    .cons CBest1_21.ch5_0 (by decide +kernel) <|
    .cons CBest1_22.ch0_0 (by decide +kernel) <|
    .cons CBest1_22.ch1_0 (by decide +kernel) <|
    .cons CBest1_22.ch2_0 (by decide +kernel) <|
    .cons CBest1_22.ch3_0 (by decide +kernel) <|
    .cons CBest1_22.ch4_0 (by decide +kernel) <|
    .cons CBest1_22.ch5_0 (by decide +kernel) <|
    .cons CBest1_22.ch6_0 (by decide +kernel) <|
    .cons CBest1_23.ch0_0 (by decide +kernel) <|
    .cons CBest1_23.ch1_0 (by decide +kernel) <|
    .cons CBest1_23.ch2_0 (by decide +kernel) <|
    .cons CBest1_23.ch3_0 (by decide +kernel) <|
    .cons CBest1_23.ch4_0 (by decide +kernel) <|
    .cons CBest1_23.ch5_0 (by decide +kernel) <|
    .cons CBest1_23.ch6_0 (by decide +kernel) <|
    .nil)
    (by decide +kernel)
  have := ends_regions V1.h34 c1_nonneg c1_lt_one q.1 q.2 iso0 iso ends_ok (by unfold c1; norm_num) (by linarith [r.c_nonneg]) r.c_le1 (X := X) (by
    simp only [refs, List.mem_cons, List.not_mem_nil, or_false]
    rintro A (rfl | rfl) B hB
    · rw [List.mem_singleton.mp hB, faces1]; exact r.region1
    · rw [List.mem_singleton.mp hB, faces2]; exact r.region2)
  rwa [faces1] at this
end L17.CEnd1
#print axioms L17.fin1
