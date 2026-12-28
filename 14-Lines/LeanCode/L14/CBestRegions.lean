import Lines.CertRegionEnds
import L14.Main
import L14.CTabF
import L14.CBestEnds
import L14.RegionA
import L14.RegionB
import L14.RegionD
import L14.CellE_1
import L14.CellE_10
import L14.CellE_11
import L14.CellE_14
import L14.CellE_15
import L14.CellE_19
import L14.CellE_20
import L14.CellE_24
import L14.CellE_26
import L14.CellE_28
import L14.CellE_29
import L14.CellE_3
import L14.CellE_31
import L14.CellE_33
import L14.CellE_4
import L14.CellE_7
import L14.CellE_9
import L14.CellO_0
import L14.CellO_1
import L14.CellO_10
import L14.CellO_11
import L14.CellO_12
import L14.CellO_13
import L14.CellO_14
import L14.CellO_15
import L14.CellO_16
import L14.CellO_17
import L14.CellO_18
import L14.CellO_19
import L14.CellO_2
import L14.CellO_20
import L14.CellO_21
import L14.CellO_22
import L14.CellO_23
import L14.CellO_24
import L14.CellO_25
import L14.CellO_26
import L14.CellO_27
import L14.CellO_28
import L14.CellO_29
import L14.CellO_3
import L14.CellO_30
import L14.CellO_31
import L14.CellO_32
import L14.CellO_33
import L14.CellO_34
import L14.CellO_35
import L14.CellO_36
import L14.CellO_37
import L14.CellO_38
import L14.CellO_39
import L14.CellO_4
import L14.CellO_40
import L14.CellO_41
import L14.CellO_42
import L14.CellO_43
import L14.CellO_44
import L14.CellO_45
import L14.CellO_46
import L14.CellO_47
import L14.CellO_48
import L14.CellO_49
import L14.CellO_5
import L14.CellO_50
import L14.CellO_51
import L14.CellO_52
import L14.CellO_53
import L14.CellO_54
import L14.CellO_55
import L14.CellO_56
import L14.CellO_57
import L14.CellO_58
import L14.CellO_59
import L14.CellO_6
import L14.CellO_60
import L14.CellO_61
import L14.CellO_62
import L14.CellO_63
import L14.CellO_64
import L14.CellO_65
import L14.CellO_66
import L14.CellO_67
import L14.CellO_68
import L14.CellO_69
import L14.CellO_7
import L14.CellO_70
import L14.CellO_71
import L14.CellO_72
import L14.CellO_73
import L14.CellO_74
import L14.CellO_75
import L14.CellO_76
import L14.CellO_77
import L14.CellO_78
import L14.CellO_79
import L14.CellO_8
import L14.CellO_80
import L14.CellO_81
import L14.CellO_82
import L14.CellO_83
import L14.CellO_84
import L14.CellO_85
import L14.CellO_86
import L14.CellO_87
import L14.CellO_88
import L14.CellO_89
import L14.CellO_9
import L14.CellO_90

/-! # 14 lines: the ends of the division for the best triangulation

Each of the 312 last boxes is contained, after a renumbering that is checked, in one of the 3 regions around the best configuration (L14/RegionA.lean, L14/RegionB.lean, L14/RegionD.lean) or in one of 288 cells without a
configuration (L14/CellE_<k>.lean, L14/CellO_<k>.lean). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace L14.CBestRegions
open Tammes Lines Lines.Pair Lines.LocK

/-- the reference triangulation `L14.half` as a numeral -/
noncomputable def G : ℕ := 326208553481708314288904241748243133487382293513202317517417672798761825612155967743439417316475222837384387061763629330732217508060045803712
/-- the renumberings from the labels of the certificate to those of `L14.half`, and back -/
noncomputable def D : List (ℕ × ℕ) := [(345918539058097835836404421758726, 508650376513385053307500766498586), (22184527528755917147739577647895, 61323867224413415954787603254530), (325315486125163644568507220105993, 305668455187763073817558963132688), (263672259366426079445489840292372, 263990113840532114665154350744332)]

abbrev Es := CBestEnds.Es
/-- the empty cells -/
def Cs : List (List (Rg 28)) := [CellE.c11001101.box, CellE.c1100111000101.box, CellE.c11001110000111.box, CellE.c11111100.box, CellE.c110010011.box, CellE.c1101110101.box, CellE.c1100101100.box, CellE.c110010111.box, CellE.c1100100100.box, CellE.c11001110100.box, CellE.c11001010.box, CellE.c11001000.box, CellE.c11111101011101.box, CellE.c11111101011110.box, CellE.c1111111000110.box, CellE.c1111110110110.box, CellE.c11111101011111.box, CellE.c111110.box, CellO.c3100.box, CellO.c3101.box, CellO.c3102.box, CellO.c3103.box, CellO.c3104.box, CellO.c3105.box, CellO.c3106.box, CellO.c3108.box, CellO.c3109.box, CellO.c3110.box, CellO.c3200.box, CellO.c3201.box, CellO.c3202.box, CellO.c3203.box, CellO.c3204.box, CellO.c3206.box, CellO.c3207.box, CellO.c3300.box, CellO.c3301.box, CellO.c3302.box, CellO.c3303.box, CellO.c3304.box, CellO.c3305.box, CellO.c3306.box, CellO.c3307.box, CellO.c3308.box, CellO.c3400.box, CellO.c3401.box, CellO.c3402.box, CellO.c3403.box, CellO.c3404.box, CellO.c3900.box, CellO.c3905.box, CellO.c3906.box, CellO.c3907.box, CellO.c3908.box, CellO.c3911.box, CellO.c3912.box, CellO.c3915.box, CellO.c3916.box, CellO.c3918.box, CellO.c36100.box, CellO.c36101.box, CellO.c36102.box, CellO.c36103.box, CellO.c36104.box, CellO.c36105.box, CellO.c36200.box, CellO.c36300.box, CellO.c39804.box, CellO.c399008.box, CellO.c399009.box, CellO.c399010.box, CellO.c399012.box, CellO.c399013.box, CellO.c399016.box, CellO.c399017.box, CellO.c399019.box, CellO.c399020.box, CellO.c399021.box, CellO.c399022.box, CellO.c399023.box, CellO.c399024.box, CellO.c399025.box, CellO.c399107.box, CellO.c399108.box, CellO.c399109.box, CellO.c399110.box, CellO.c399112.box, CellO.c399114.box, CellO.c399115.box, CellO.c399116.box, CellO.c399118.box, CellO.c399119.box, CellO.c399120.box, CellO.c399122.box, CellO.c399123.box, CellO.c399124.box, CellO.c3501250300.box, CellO.c3501250301.box, CellO.c3501250302.box, CellO.c3501250303.box, CellO.c3501291500.box, CellO.c3501291501.box, CellO.c4201383900.box, CellO.c4201522001.box, CellO.c4202031702.box, CellO.c4202031717.box, CellO.c4202081901.box, CellO.c4202081902.box, CellO.c4202081903.box, CellO.c4202081904.box, CellO.c4202081905.box, CellO.c4202081906.box, CellO.c4202081907.box, CellO.c4202081909.box, CellO.c4202110300.box, CellO.c4202110302.box, CellO.c4202110303.box, CellO.c4202110304.box, CellO.c4202110305.box, CellO.c4202110306.box, CellO.c4202110307.box, CellO.c4202110308.box, CellO.c4202130900.box, CellO.c4202130902.box, CellO.c4202130903.box, CellO.c4202130904.box, CellO.c4202130905.box, CellO.c4202130906.box, CellO.c4202130907.box, CellO.c4202130908.box, CellO.c4202130910.box, CellO.c4202130911.box, CellO.c4202130912.box, CellO.c4202130913.box, CellO.c4202130916.box, CellO.c4202130919.box, CellO.c4202130920.box, CellO.c4202130922.box, CellO.c4202130923.box, CellO.c4202171500.box, CellO.c4202171501.box, CellO.c4202171502.box, CellO.c4202171503.box, CellO.c4202171504.box, CellO.c4202171505.box, CellO.c4202171506.box, CellO.c4202171507.box, CellO.c4202171508.box, CellO.c4202171511.box, CellO.c4301351400.box, CellO.c4301523601.box, CellO.c4302032005.box, CellO.c4302032018.box, CellO.c4302032019.box, CellO.c4302082500.box, CellO.c4302082501.box, CellO.c4302082502.box, CellO.c4302082503.box, CellO.c4302082504.box, CellO.c4302082505.box, CellO.c4302082506.box, CellO.c4302110400.box, CellO.c4302110401.box, CellO.c4302110402.box, CellO.c4302110403.box, CellO.c4302110404.box, CellO.c4302110405.box, CellO.c4302110407.box, CellO.c4302130800.box, CellO.c4302130801.box, CellO.c4302130802.box, CellO.c4302130803.box, CellO.c4302130804.box, CellO.c4302130805.box, CellO.c4302130806.box, CellO.c4302130807.box, CellO.c4302130808.box, CellO.c4302130809.box, CellO.c4302130810.box, CellO.c4302130812.box, CellO.c4302171500.box, CellO.c4302171502.box, CellO.c4302171503.box, CellO.c4401341500.box, CellO.c4401341504.box, CellO.c4401341505.box, CellO.c4401393000.box, CellO.c4401393001.box, CellO.c4401553502.box, CellO.c4401553503.box, CellO.c4402011300.box, CellO.c4402011301.box, CellO.c4402011302.box, CellO.c4402011303.box, CellO.c4402011306.box, CellO.c4402011307.box, CellO.c4402011308.box, CellO.c4402011313.box, CellO.c4402011320.box, CellO.c4402061500.box, CellO.c4402061504.box, CellO.c4402061505.box, CellO.c4402061507.box, CellO.c4402061508.box, CellO.c4402110200.box, CellO.c4402110201.box, CellO.c4402110202.box, CellO.c4402110203.box, CellO.c4402110204.box, CellO.c4402110206.box, CellO.c4402110207.box, CellO.c4402130800.box, CellO.c4402130801.box, CellO.c4402130802.box, CellO.c4402130803.box, CellO.c4402130805.box, CellO.c4402130806.box, CellO.c4402130807.box, CellO.c4402130808.box, CellO.c4402130809.box, CellO.c4402130810.box, CellO.c4402130811.box, CellO.c4402130812.box, CellO.c4402130813.box, CellO.c4402171600.box, CellO.c4402171601.box, CellO.c4402171602.box, CellO.c4402171603.box, CellO.c4402171604.box, CellO.c4402171605.box, CellO.c4501330600.box, CellO.c4501330601.box, CellO.c4501553500.box, CellO.c4501553501.box, CellO.c4501553502.box, CellO.c4501553503.box, CellO.c4502011400.box, CellO.c4502011401.box, CellO.c4502011402.box, CellO.c4502011404.box, CellO.c4502011410.box, CellO.c4502011411.box, CellO.c4502011414.box, CellO.c4502011423.box, CellO.c4502011424.box, CellO.c4502062604.box, CellO.c4502062605.box, CellO.c4502062606.box, CellO.c4502062607.box, CellO.c4502062608.box, CellO.c4502062609.box, CellO.c4502062610.box, CellO.c4502062611.box, CellO.c4502110200.box, CellO.c4502110201.box, CellO.c4502110202.box, CellO.c4502110203.box, CellO.c4502110204.box, CellO.c4502110205.box, CellO.c4502110206.box, CellO.c4502130800.box, CellO.c4502130801.box, CellO.c4502130802.box, CellO.c4502130803.box, CellO.c4502130804.box, CellO.c4502130805.box, CellO.c4502130806.box, CellO.c4502130807.box, CellO.c4502130808.box, CellO.c4502130809.box, CellO.c4502130810.box, CellO.c4502130811.box, CellO.c4502130812.box, CellO.c4502130813.box, CellO.c4502130814.box, CellO.c4502171500.box, CellO.c4502171501.box, CellO.c4502171502.box, CellO.c4502171503.box, CellO.c4502171504.box, CellO.c4502171505.box, CellO.c4502171506.box, CellO.c4502171507.box, CellO.c4502171508.box, CellO.c4502171509.box, CellO.c4502171510.box, CellO.c4502171511.box, CellO.c4502171512.box]
private def cellGroup0 : List (List (Rg 28)) := [CellE.c11001101.box, CellE.c1100111000101.box, CellE.c11001110000111.box, CellE.c11111100.box, CellE.c110010011.box, CellE.c1101110101.box, CellE.c1100101100.box, CellE.c110010111.box, CellE.c1100100100.box, CellE.c11001110100.box, CellE.c11001010.box, CellE.c11001000.box]
private theorem cellsOK0 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup0, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellE.c11001101.leaf r, CellE.c1100111000101.leaf r, CellE.c11001110000111.leaf r, CellE.c11111100.leaf r, CellE.c110010011.leaf r, CellE.c1101110101.leaf r, CellE.c1100101100.leaf r, CellE.c110010111.leaf r, CellE.c1100100100.leaf r, CellE.c11001110100.leaf r, CellE.c11001010.leaf r, CellE.c11001000.leaf r⟩
private def cellGroup1 : List (List (Rg 28)) := [CellE.c11111101011101.box, CellE.c11111101011110.box, CellE.c1111111000110.box, CellE.c1111110110110.box, CellE.c11111101011111.box, CellE.c111110.box, CellO.c3100.box, CellO.c3101.box, CellO.c3102.box, CellO.c3103.box, CellO.c3104.box, CellO.c3105.box]
private theorem cellsOK1 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup1, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellE.c11111101011101.leaf r, CellE.c11111101011110.leaf r, CellE.c1111111000110.leaf r, CellE.c1111110110110.leaf r, CellE.c11111101011111.leaf r, CellE.c111110.leaf r, CellO.c3100.leaf r, CellO.c3101.leaf r, CellO.c3102.leaf r, CellO.c3103.leaf r, CellO.c3104.leaf r, CellO.c3105.leaf r⟩
private def cellGroup2 : List (List (Rg 28)) := [CellO.c3106.box, CellO.c3108.box, CellO.c3109.box, CellO.c3110.box, CellO.c3200.box, CellO.c3201.box, CellO.c3202.box, CellO.c3203.box, CellO.c3204.box, CellO.c3206.box, CellO.c3207.box, CellO.c3300.box]
private theorem cellsOK2 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup2, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c3106.leaf r, CellO.c3108.leaf r, CellO.c3109.leaf r, CellO.c3110.leaf r, CellO.c3200.leaf r, CellO.c3201.leaf r, CellO.c3202.leaf r, CellO.c3203.leaf r, CellO.c3204.leaf r, CellO.c3206.leaf r, CellO.c3207.leaf r, CellO.c3300.leaf r⟩
private def cellGroup3 : List (List (Rg 28)) := [CellO.c3301.box, CellO.c3302.box, CellO.c3303.box, CellO.c3304.box, CellO.c3305.box, CellO.c3306.box, CellO.c3307.box, CellO.c3308.box, CellO.c3400.box, CellO.c3401.box, CellO.c3402.box, CellO.c3403.box]
private theorem cellsOK3 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup3, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c3301.leaf r, CellO.c3302.leaf r, CellO.c3303.leaf r, CellO.c3304.leaf r, CellO.c3305.leaf r, CellO.c3306.leaf r, CellO.c3307.leaf r, CellO.c3308.leaf r, CellO.c3400.leaf r, CellO.c3401.leaf r, CellO.c3402.leaf r, CellO.c3403.leaf r⟩
private def cellGroup4 : List (List (Rg 28)) := [CellO.c3404.box, CellO.c3900.box, CellO.c3905.box, CellO.c3906.box, CellO.c3907.box, CellO.c3908.box, CellO.c3911.box, CellO.c3912.box, CellO.c3915.box, CellO.c3916.box, CellO.c3918.box, CellO.c36100.box]
private theorem cellsOK4 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup4, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup4, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c3404.leaf r, CellO.c3900.leaf r, CellO.c3905.leaf r, CellO.c3906.leaf r, CellO.c3907.leaf r, CellO.c3908.leaf r, CellO.c3911.leaf r, CellO.c3912.leaf r, CellO.c3915.leaf r, CellO.c3916.leaf r, CellO.c3918.leaf r, CellO.c36100.leaf r⟩
private def cellGroup5 : List (List (Rg 28)) := [CellO.c36101.box, CellO.c36102.box, CellO.c36103.box, CellO.c36104.box, CellO.c36105.box, CellO.c36200.box, CellO.c36300.box, CellO.c39804.box, CellO.c399008.box, CellO.c399009.box, CellO.c399010.box, CellO.c399012.box]
private theorem cellsOK5 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup5, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup5, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c36101.leaf r, CellO.c36102.leaf r, CellO.c36103.leaf r, CellO.c36104.leaf r, CellO.c36105.leaf r, CellO.c36200.leaf r, CellO.c36300.leaf r, CellO.c39804.leaf r, CellO.c399008.leaf r, CellO.c399009.leaf r, CellO.c399010.leaf r, CellO.c399012.leaf r⟩
private def cellGroup6 : List (List (Rg 28)) := [CellO.c399013.box, CellO.c399016.box, CellO.c399017.box, CellO.c399019.box, CellO.c399020.box, CellO.c399021.box, CellO.c399022.box, CellO.c399023.box, CellO.c399024.box, CellO.c399025.box, CellO.c399107.box, CellO.c399108.box]
private theorem cellsOK6 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup6, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup6, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c399013.leaf r, CellO.c399016.leaf r, CellO.c399017.leaf r, CellO.c399019.leaf r, CellO.c399020.leaf r, CellO.c399021.leaf r, CellO.c399022.leaf r, CellO.c399023.leaf r, CellO.c399024.leaf r, CellO.c399025.leaf r, CellO.c399107.leaf r, CellO.c399108.leaf r⟩
private def cellGroup7 : List (List (Rg 28)) := [CellO.c399109.box, CellO.c399110.box, CellO.c399112.box, CellO.c399114.box, CellO.c399115.box, CellO.c399116.box, CellO.c399118.box, CellO.c399119.box, CellO.c399120.box, CellO.c399122.box, CellO.c399123.box, CellO.c399124.box]
private theorem cellsOK7 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup7, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup7, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c399109.leaf r, CellO.c399110.leaf r, CellO.c399112.leaf r, CellO.c399114.leaf r, CellO.c399115.leaf r, CellO.c399116.leaf r, CellO.c399118.leaf r, CellO.c399119.leaf r, CellO.c399120.leaf r, CellO.c399122.leaf r, CellO.c399123.leaf r, CellO.c399124.leaf r⟩
private def cellGroup8 : List (List (Rg 28)) := [CellO.c3501250300.box, CellO.c3501250301.box, CellO.c3501250302.box, CellO.c3501250303.box, CellO.c3501291500.box, CellO.c3501291501.box, CellO.c4201383900.box, CellO.c4201522001.box, CellO.c4202031702.box, CellO.c4202031717.box, CellO.c4202081901.box, CellO.c4202081902.box]
private theorem cellsOK8 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup8, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup8, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c3501250300.leaf r, CellO.c3501250301.leaf r, CellO.c3501250302.leaf r, CellO.c3501250303.leaf r, CellO.c3501291500.leaf r, CellO.c3501291501.leaf r, CellO.c4201383900.leaf r, CellO.c4201522001.leaf r, CellO.c4202031702.leaf r, CellO.c4202031717.leaf r, CellO.c4202081901.leaf r, CellO.c4202081902.leaf r⟩
private def cellGroup9 : List (List (Rg 28)) := [CellO.c4202081903.box, CellO.c4202081904.box, CellO.c4202081905.box, CellO.c4202081906.box, CellO.c4202081907.box, CellO.c4202081909.box, CellO.c4202110300.box, CellO.c4202110302.box, CellO.c4202110303.box, CellO.c4202110304.box, CellO.c4202110305.box, CellO.c4202110306.box]
private theorem cellsOK9 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup9, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup9, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4202081903.leaf r, CellO.c4202081904.leaf r, CellO.c4202081905.leaf r, CellO.c4202081906.leaf r, CellO.c4202081907.leaf r, CellO.c4202081909.leaf r, CellO.c4202110300.leaf r, CellO.c4202110302.leaf r, CellO.c4202110303.leaf r, CellO.c4202110304.leaf r, CellO.c4202110305.leaf r, CellO.c4202110306.leaf r⟩
private def cellGroup10 : List (List (Rg 28)) := [CellO.c4202110307.box, CellO.c4202110308.box, CellO.c4202130900.box, CellO.c4202130902.box, CellO.c4202130903.box, CellO.c4202130904.box, CellO.c4202130905.box, CellO.c4202130906.box, CellO.c4202130907.box, CellO.c4202130908.box, CellO.c4202130910.box, CellO.c4202130911.box]
private theorem cellsOK10 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup10, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup10, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4202110307.leaf r, CellO.c4202110308.leaf r, CellO.c4202130900.leaf r, CellO.c4202130902.leaf r, CellO.c4202130903.leaf r, CellO.c4202130904.leaf r, CellO.c4202130905.leaf r, CellO.c4202130906.leaf r, CellO.c4202130907.leaf r, CellO.c4202130908.leaf r, CellO.c4202130910.leaf r, CellO.c4202130911.leaf r⟩
private def cellGroup11 : List (List (Rg 28)) := [CellO.c4202130912.box, CellO.c4202130913.box, CellO.c4202130916.box, CellO.c4202130919.box, CellO.c4202130920.box, CellO.c4202130922.box, CellO.c4202130923.box, CellO.c4202171500.box, CellO.c4202171501.box, CellO.c4202171502.box, CellO.c4202171503.box, CellO.c4202171504.box]
private theorem cellsOK11 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup11, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup11, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4202130912.leaf r, CellO.c4202130913.leaf r, CellO.c4202130916.leaf r, CellO.c4202130919.leaf r, CellO.c4202130920.leaf r, CellO.c4202130922.leaf r, CellO.c4202130923.leaf r, CellO.c4202171500.leaf r, CellO.c4202171501.leaf r, CellO.c4202171502.leaf r, CellO.c4202171503.leaf r, CellO.c4202171504.leaf r⟩
private def cellGroup12 : List (List (Rg 28)) := [CellO.c4202171505.box, CellO.c4202171506.box, CellO.c4202171507.box, CellO.c4202171508.box, CellO.c4202171511.box, CellO.c4301351400.box, CellO.c4301523601.box, CellO.c4302032005.box, CellO.c4302032018.box, CellO.c4302032019.box, CellO.c4302082500.box, CellO.c4302082501.box]
private theorem cellsOK12 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup12, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup12, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4202171505.leaf r, CellO.c4202171506.leaf r, CellO.c4202171507.leaf r, CellO.c4202171508.leaf r, CellO.c4202171511.leaf r, CellO.c4301351400.leaf r, CellO.c4301523601.leaf r, CellO.c4302032005.leaf r, CellO.c4302032018.leaf r, CellO.c4302032019.leaf r, CellO.c4302082500.leaf r, CellO.c4302082501.leaf r⟩
private def cellGroup13 : List (List (Rg 28)) := [CellO.c4302082502.box, CellO.c4302082503.box, CellO.c4302082504.box, CellO.c4302082505.box, CellO.c4302082506.box, CellO.c4302110400.box, CellO.c4302110401.box, CellO.c4302110402.box, CellO.c4302110403.box, CellO.c4302110404.box, CellO.c4302110405.box, CellO.c4302110407.box]
private theorem cellsOK13 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup13, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup13, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4302082502.leaf r, CellO.c4302082503.leaf r, CellO.c4302082504.leaf r, CellO.c4302082505.leaf r, CellO.c4302082506.leaf r, CellO.c4302110400.leaf r, CellO.c4302110401.leaf r, CellO.c4302110402.leaf r, CellO.c4302110403.leaf r, CellO.c4302110404.leaf r, CellO.c4302110405.leaf r, CellO.c4302110407.leaf r⟩
private def cellGroup14 : List (List (Rg 28)) := [CellO.c4302130800.box, CellO.c4302130801.box, CellO.c4302130802.box, CellO.c4302130803.box, CellO.c4302130804.box, CellO.c4302130805.box, CellO.c4302130806.box, CellO.c4302130807.box, CellO.c4302130808.box, CellO.c4302130809.box, CellO.c4302130810.box, CellO.c4302130812.box]
private theorem cellsOK14 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup14, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup14, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4302130800.leaf r, CellO.c4302130801.leaf r, CellO.c4302130802.leaf r, CellO.c4302130803.leaf r, CellO.c4302130804.leaf r, CellO.c4302130805.leaf r, CellO.c4302130806.leaf r, CellO.c4302130807.leaf r, CellO.c4302130808.leaf r, CellO.c4302130809.leaf r, CellO.c4302130810.leaf r, CellO.c4302130812.leaf r⟩
private def cellGroup15 : List (List (Rg 28)) := [CellO.c4302171500.box, CellO.c4302171502.box, CellO.c4302171503.box, CellO.c4401341500.box, CellO.c4401341504.box, CellO.c4401341505.box, CellO.c4401393000.box, CellO.c4401393001.box, CellO.c4401553502.box, CellO.c4401553503.box, CellO.c4402011300.box, CellO.c4402011301.box]
private theorem cellsOK15 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup15, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup15, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4302171500.leaf r, CellO.c4302171502.leaf r, CellO.c4302171503.leaf r, CellO.c4401341500.leaf r, CellO.c4401341504.leaf r, CellO.c4401341505.leaf r, CellO.c4401393000.leaf r, CellO.c4401393001.leaf r, CellO.c4401553502.leaf r, CellO.c4401553503.leaf r, CellO.c4402011300.leaf r, CellO.c4402011301.leaf r⟩
private def cellGroup16 : List (List (Rg 28)) := [CellO.c4402011302.box, CellO.c4402011303.box, CellO.c4402011306.box, CellO.c4402011307.box, CellO.c4402011308.box, CellO.c4402011313.box, CellO.c4402011320.box, CellO.c4402061500.box, CellO.c4402061504.box, CellO.c4402061505.box, CellO.c4402061507.box, CellO.c4402061508.box]
private theorem cellsOK16 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup16, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup16, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4402011302.leaf r, CellO.c4402011303.leaf r, CellO.c4402011306.leaf r, CellO.c4402011307.leaf r, CellO.c4402011308.leaf r, CellO.c4402011313.leaf r, CellO.c4402011320.leaf r, CellO.c4402061500.leaf r, CellO.c4402061504.leaf r, CellO.c4402061505.leaf r, CellO.c4402061507.leaf r, CellO.c4402061508.leaf r⟩
private def cellGroup17 : List (List (Rg 28)) := [CellO.c4402110200.box, CellO.c4402110201.box, CellO.c4402110202.box, CellO.c4402110203.box, CellO.c4402110204.box, CellO.c4402110206.box, CellO.c4402110207.box, CellO.c4402130800.box, CellO.c4402130801.box, CellO.c4402130802.box, CellO.c4402130803.box, CellO.c4402130805.box]
private theorem cellsOK17 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup17, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup17, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4402110200.leaf r, CellO.c4402110201.leaf r, CellO.c4402110202.leaf r, CellO.c4402110203.leaf r, CellO.c4402110204.leaf r, CellO.c4402110206.leaf r, CellO.c4402110207.leaf r, CellO.c4402130800.leaf r, CellO.c4402130801.leaf r, CellO.c4402130802.leaf r, CellO.c4402130803.leaf r, CellO.c4402130805.leaf r⟩
private def cellGroup18 : List (List (Rg 28)) := [CellO.c4402130806.box, CellO.c4402130807.box, CellO.c4402130808.box, CellO.c4402130809.box, CellO.c4402130810.box, CellO.c4402130811.box, CellO.c4402130812.box, CellO.c4402130813.box, CellO.c4402171600.box, CellO.c4402171601.box, CellO.c4402171602.box, CellO.c4402171603.box]
private theorem cellsOK18 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup18, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup18, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4402130806.leaf r, CellO.c4402130807.leaf r, CellO.c4402130808.leaf r, CellO.c4402130809.leaf r, CellO.c4402130810.leaf r, CellO.c4402130811.leaf r, CellO.c4402130812.leaf r, CellO.c4402130813.leaf r, CellO.c4402171600.leaf r, CellO.c4402171601.leaf r, CellO.c4402171602.leaf r, CellO.c4402171603.leaf r⟩
private def cellGroup19 : List (List (Rg 28)) := [CellO.c4402171604.box, CellO.c4402171605.box, CellO.c4501330600.box, CellO.c4501330601.box, CellO.c4501553500.box, CellO.c4501553501.box, CellO.c4501553502.box, CellO.c4501553503.box, CellO.c4502011400.box, CellO.c4502011401.box, CellO.c4502011402.box, CellO.c4502011404.box]
private theorem cellsOK19 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup19, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup19, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4402171604.leaf r, CellO.c4402171605.leaf r, CellO.c4501330600.leaf r, CellO.c4501330601.leaf r, CellO.c4501553500.leaf r, CellO.c4501553501.leaf r, CellO.c4501553502.leaf r, CellO.c4501553503.leaf r, CellO.c4502011400.leaf r, CellO.c4502011401.leaf r, CellO.c4502011402.leaf r, CellO.c4502011404.leaf r⟩
private def cellGroup20 : List (List (Rg 28)) := [CellO.c4502011410.box, CellO.c4502011411.box, CellO.c4502011414.box, CellO.c4502011423.box, CellO.c4502011424.box, CellO.c4502062604.box, CellO.c4502062605.box, CellO.c4502062606.box, CellO.c4502062607.box, CellO.c4502062608.box, CellO.c4502062609.box, CellO.c4502062610.box]
private theorem cellsOK20 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup20, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup20, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4502011410.leaf r, CellO.c4502011411.leaf r, CellO.c4502011414.leaf r, CellO.c4502011423.leaf r, CellO.c4502011424.leaf r, CellO.c4502062604.leaf r, CellO.c4502062605.leaf r, CellO.c4502062606.leaf r, CellO.c4502062607.leaf r, CellO.c4502062608.leaf r, CellO.c4502062609.leaf r, CellO.c4502062610.leaf r⟩
private def cellGroup21 : List (List (Rg 28)) := [CellO.c4502062611.box, CellO.c4502110200.box, CellO.c4502110201.box, CellO.c4502110202.box, CellO.c4502110203.box, CellO.c4502110204.box, CellO.c4502110205.box, CellO.c4502110206.box, CellO.c4502130800.box, CellO.c4502130801.box, CellO.c4502130802.box, CellO.c4502130803.box]
private theorem cellsOK21 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup21, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup21, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4502062611.leaf r, CellO.c4502110200.leaf r, CellO.c4502110201.leaf r, CellO.c4502110202.leaf r, CellO.c4502110203.leaf r, CellO.c4502110204.leaf r, CellO.c4502110205.leaf r, CellO.c4502110206.leaf r, CellO.c4502130800.leaf r, CellO.c4502130801.leaf r, CellO.c4502130802.leaf r, CellO.c4502130803.leaf r⟩
private def cellGroup22 : List (List (Rg 28)) := [CellO.c4502130804.box, CellO.c4502130805.box, CellO.c4502130806.box, CellO.c4502130807.box, CellO.c4502130808.box, CellO.c4502130809.box, CellO.c4502130810.box, CellO.c4502130811.box, CellO.c4502130812.box, CellO.c4502130813.box, CellO.c4502130814.box, CellO.c4502171500.box]
private theorem cellsOK22 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup22, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup22, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4502130804.leaf r, CellO.c4502130805.leaf r, CellO.c4502130806.leaf r, CellO.c4502130807.leaf r, CellO.c4502130808.leaf r, CellO.c4502130809.leaf r, CellO.c4502130810.leaf r, CellO.c4502130811.leaf r, CellO.c4502130812.leaf r, CellO.c4502130813.leaf r, CellO.c4502130814.leaf r, CellO.c4502171500.leaf r⟩
private def cellGroup23 : List (List (Rg 28)) := [CellO.c4502171501.box, CellO.c4502171502.box, CellO.c4502171503.box, CellO.c4502171504.box, CellO.c4502171505.box, CellO.c4502171506.box, CellO.c4502171507.box, CellO.c4502171508.box, CellO.c4502171509.box, CellO.c4502171510.box, CellO.c4502171511.box, CellO.c4502171512.box]
private theorem cellsOK23 {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ cellGroup23, NoneIn L14.h28 c 100000 L14.faces B := by
  simp only [cellGroup23, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨CellO.c4502171501.leaf r, CellO.c4502171502.leaf r, CellO.c4502171503.leaf r, CellO.c4502171504.leaf r, CellO.c4502171505.leaf r, CellO.c4502171506.leaf r, CellO.c4502171507.leaf r, CellO.c4502171508.leaf r, CellO.c4502171509.leaf r, CellO.c4502171510.leaf r, CellO.c4502171511.leaf r, CellO.c4502171512.leaf r⟩
private theorem allCells {c : ℝ} {X : Fin 14 → V} (r : IsX c X) : ∀ B ∈ Cs, NoneIn L14.h28 c 100000 L14.faces B := by
  change ∀ B ∈ ((cellGroup0 ++ (cellGroup1 ++ (cellGroup2 ++ (cellGroup3 ++ (cellGroup4 ++ (cellGroup5 ++ (cellGroup6 ++ (cellGroup7 ++ (cellGroup8 ++ (cellGroup9 ++ (cellGroup10 ++ (cellGroup11 ++ (cellGroup12 ++ (cellGroup13 ++ (cellGroup14 ++ (cellGroup15 ++ (cellGroup16 ++ (cellGroup17 ++ (cellGroup18 ++ (cellGroup19 ++ (cellGroup20 ++ (cellGroup21 ++ (cellGroup22 ++ cellGroup23)))))))))))))))))))))))), NoneIn L14.h28 c 100000 L14.faces B
  simp only [List.forall_mem_append]
  exact ⟨cellsOK0 r, cellsOK1 r, cellsOK2 r, cellsOK3 r, cellsOK4 r, cellsOK5 r, cellsOK6 r, cellsOK7 r, cellsOK8 r, cellsOK9 r, cellsOK10 r, cellsOK11 r, cellsOK12 r, cellsOK13 r, cellsOK14 r, cellsOK15 r, cellsOK16 r, cellsOK17 r, cellsOK18 r, cellsOK19 r, cellsOK20 r, cellsOK21 r, cellsOK22 r, cellsOK23 r⟩
theorem G_half : triQ 28 14 G = L14.half := by decide +kernel
theorem faces_eq : full L14.h28 (triQ 28 14 G) = L14.faces := by rw [G_half]; rfl
theorem iso : (D.all fun d => isoQ 14 CBestHeader.p0.c.M.F G d.1 d.2) = true := by decide +kernel
/-- Check the indicated member of a list. A missing index fails. -/
private def pickAt (xs : List α) (i : Nat) (p : α → Bool) : Bool :=
  (xs[i]?).any p

private theorem pickAt_sound {xs : List α} {i : Nat} {p : α → Bool}
    (h : pickAt xs i p = true) : xs.any p = true := by
  unfold pickAt at h
  cases e : xs[i]? with
  | none => simp [e] at h
  | some a =>
    exact List.any_eq_true.mpr ⟨a, List.mem_of_getElem? e, by simpa [e] using h⟩

/-- Each box carries one renumbering and one region or empty cell. -/
private def chosenEnds (ds : List δ) (bs : List β) (cs : List γ)
    (b : α → δ → β → Bool) (c : α → δ → γ → Bool) :
    List α → List (Nat × Bool × Nat) → Bool
  | [], [] => true
  | z :: zs, (i, isCell, j) :: ws =>
    (pickAt ds i fun d => if isCell then pickAt cs j (c z d) else pickAt bs j (b z d))
      && chosenEnds ds bs cs b c zs ws
  | _, _ => false

private theorem chosenEnds_sound {ds : List δ} {bs : List β} {cs : List γ}
    {b : α → δ → β → Bool} {c : α → δ → γ → Bool}
    (zs : List α) (ws : List (Nat × Bool × Nat)) (h : chosenEnds ds bs cs b c zs ws = true) :
    (zs.all fun z => ds.any fun d => bs.any (b z d) || cs.any (c z d)) = true := by
  induction zs generalizing ws with
  | nil => rfl
  | cons z zs ih =>
    cases ws with
    | nil => simp [chosenEnds] at h
    | cons w ws =>
      rcases w with ⟨i, flag, j⟩
      have ⟨hw, ht⟩ := (Bool.and_eq_true _ _).mp h
      apply (Bool.and_eq_true _ _).mpr
      refine ⟨?_, ih ws ht⟩
      obtain ⟨d,hd,hq⟩ := List.any_eq_true.mp (pickAt_sound hw)
      refine List.any_eq_true.mpr ⟨d, hd, Bool.or_eq_true _ _ |>.mpr ?_⟩
      cases flag with
      | false => exact Or.inl (pickAt_sound hq)
      | true => exact Or.inr (pickAt_sound hq)

private def witnesses : List (Nat × Bool × Nat) := [(0, false, 0), (1, false, 0), (2, false, 0), (3, false, 0), (1, true, 17), (1, false, 1), (1, false, 2), (3, false, 1), (3, true, 0), (1, true, 15), (1, true, 0), (1, true, 3), (3, true, 4), (3, false, 2), (3, true, 15), (0, false, 1), (2, false, 1), (3, true, 17), (3, true, 3), (3, true, 14), (1, true, 13), (3, true, 12), (0, false, 2), (0, true, 11), (0, true, 17), (0, true, 3), (0, true, 8), (0, true, 4), (2, false, 2), (0, true, 10), (1, true, 5), (0, true, 6), (0, true, 7), (0, true, 12), (0, true, 16), (0, true, 24), (1, true, 42), (0, true, 0), (0, true, 9), (1, true, 30), (1, true, 24), (1, true, 34), (1, true, 25), (1, true, 44), (1, true, 45), (1, true, 26), (1, true, 33), (1, true, 36), (1, true, 40), (1, true, 23), (0, true, 15), (1, true, 21), (1, true, 38), (1, true, 37), (3, true, 43), (1, true, 39), (1, true, 43), (1, true, 18), (1, true, 61), (1, true, 65), (0, true, 103), (0, true, 150), (1, true, 72), (1, true, 83), (1, true, 84), (2, true, 161), (2, true, 205), (2, true, 114), (1, true, 207), (2, true, 253), (2, true, 250), (2, true, 209), (2, true, 164), (2, true, 167), (2, true, 122), (1, true, 261), (2, true, 212), (3, true, 169), (1, true, 19), (1, true, 31), (1, true, 46), (1, true, 67), (1, true, 63), (2, true, 232), (1, true, 233), (1, true, 238), (0, true, 192), (2, true, 239), (2, true, 197), (1, true, 100), (1, true, 27), (1, true, 102), (1, true, 56), (1, true, 57), (1, true, 52), (1, true, 187), (1, true, 78), (1, true, 76), (0, true, 119), (1, true, 165), (0, true, 166), (1, true, 206), (2, true, 117), (0, true, 255), (0, true, 85), (2, true, 262), (3, true, 267), (0, true, 132), (2, true, 130), (0, true, 128), (2, true, 173), (2, true, 129), (1, true, 230), (1, true, 149), (2, true, 53), (3, true, 190), (3, true, 191), (3, true, 194), (3, true, 196), (2, true, 58), (1, true, 241), (1, true, 185), (1, true, 184), (2, true, 244), (2, true, 198), (1, true, 104), (0, true, 71), (0, true, 193), (0, true, 195), (3, true, 74), (0, true, 77), (3, true, 91), (3, true, 89), (0, true, 95), (0, true, 92), (0, true, 152), (1, true, 70), (3, true, 79), (3, true, 73), (3, true, 94), (1, true, 82), (1, true, 186), (1, true, 90), (1, true, 97), (1, true, 99), (1, true, 49), (1, true, 231), (1, true, 80), (1, true, 183), (1, true, 28), (1, true, 59), (1, true, 29), (1, true, 32), (1, true, 35), (2, true, 234), (1, true, 188), (2, true, 237), (1, true, 240), (2, true, 235), (2, true, 189), (1, true, 236), (1, true, 242), (1, true, 41), (2, true, 1), (0, true, 2), (1, true, 22), (1, true, 48), (1, true, 64), (1, true, 96), (1, true, 60), (1, true, 98), (1, true, 62), (1, true, 66), (1, true, 50), (1, true, 151), (1, true, 20), (1, true, 47), (2, true, 93), (3, true, 243), (2, true, 111), (2, true, 257), (2, true, 168), (2, true, 211), (2, true, 260), (1, true, 101), (1, true, 68), (3, true, 86), (3, true, 199), (1, true, 88), (1, true, 162), (2, true, 204), (2, true, 258), (1, true, 163), (2, true, 116), (1, true, 202), (1, true, 248), (1, true, 108), (3, true, 245), (3, true, 249), (2, true, 110), (3, true, 246), (3, true, 154), (1, true, 107), (2, true, 105), (1, true, 256), (0, true, 51), (0, true, 155), (3, true, 112), (3, true, 158), (0, true, 156), (0, true, 252), (0, true, 251), (0, true, 113), (0, true, 203), (1, true, 157), (1, true, 120), (1, true, 127), (1, true, 172), (0, true, 210), (0, true, 121), (3, true, 259), (0, true, 118), (3, true, 215), (1, true, 269), (3, true, 123), (0, true, 124), (0, true, 126), (0, true, 125), (0, true, 265), (0, true, 213), (0, true, 171), (3, true, 263), (3, true, 170), (3, true, 264), (0, true, 131), (1, true, 174), (0, true, 175), (0, true, 266), (3, true, 214), (0, true, 133), (0, true, 271), (0, true, 178), (0, true, 219), (0, true, 270), (3, true, 177), (0, true, 217), (1, true, 75), (1, true, 81), (1, true, 69), (1, true, 87), (1, true, 54), (1, true, 55), (1, true, 115), (1, true, 208), (2, true, 254), (1, true, 160), (1, true, 159), (0, true, 200), (0, true, 106), (0, true, 247), (0, true, 109), (0, true, 153), (0, true, 201), (2, true, 135), (2, true, 218), (2, true, 176), (2, true, 137), (2, true, 134), (2, true, 268), (2, true, 216), (2, true, 136), (0, true, 274), (2, true, 138), (0, true, 273), (3, true, 179), (1, true, 222), (0, true, 223), (0, true, 272), (2, true, 220), (2, true, 221), (3, true, 275), (0, true, 139), (0, true, 279), (0, true, 280), (0, true, 145), (0, true, 224), (0, true, 277), (1, true, 142), (0, true, 144), (1, true, 225), (3, true, 143), (0, true, 180), (0, true, 141), (1, true, 276), (3, true, 140), (1, true, 278), (1, true, 281), (1, true, 147), (0, true, 226), (1, true, 283), (1, true, 284), (0, true, 146), (1, true, 285), (1, true, 228), (2, true, 229), (2, true, 286), (2, true, 181), (3, true, 227), (1, true, 282), (0, true, 182), (0, true, 287), (0, true, 148)]
private def admissible (Z : Nat) : Bool := (fun Z => D.any fun d => ([RegA.region, RegB.region, RegD.region].any fun B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z) || Cs.any fun B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z) Z
private def exitGroup0 : List Nat := (Es.drop 0).take 12
private theorem groupOK0 : exitGroup0.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup0 ((witnesses.drop 0).take 12)
  decide +kernel
private def exitGroup1 : List Nat := (Es.drop 12).take 12
private theorem groupOK1 : exitGroup1.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup1 ((witnesses.drop 12).take 12)
  decide +kernel
private def exitGroup2 : List Nat := (Es.drop 24).take 12
private theorem groupOK2 : exitGroup2.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup2 ((witnesses.drop 24).take 12)
  decide +kernel
private def exitGroup3 : List Nat := (Es.drop 36).take 12
private theorem groupOK3 : exitGroup3.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup3 ((witnesses.drop 36).take 12)
  decide +kernel
private def exitGroup4 : List Nat := (Es.drop 48).take 12
private theorem groupOK4 : exitGroup4.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup4 ((witnesses.drop 48).take 12)
  decide +kernel
private def exitGroup5 : List Nat := (Es.drop 60).take 12
private theorem groupOK5 : exitGroup5.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup5 ((witnesses.drop 60).take 12)
  decide +kernel
private def exitGroup6 : List Nat := (Es.drop 72).take 12
private theorem groupOK6 : exitGroup6.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup6 ((witnesses.drop 72).take 12)
  decide +kernel
private def exitGroup7 : List Nat := (Es.drop 84).take 12
private theorem groupOK7 : exitGroup7.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup7 ((witnesses.drop 84).take 12)
  decide +kernel
private def exitGroup8 : List Nat := (Es.drop 96).take 12
private theorem groupOK8 : exitGroup8.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup8 ((witnesses.drop 96).take 12)
  decide +kernel
private def exitGroup9 : List Nat := (Es.drop 108).take 12
private theorem groupOK9 : exitGroup9.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup9 ((witnesses.drop 108).take 12)
  decide +kernel
private def exitGroup10 : List Nat := (Es.drop 120).take 12
private theorem groupOK10 : exitGroup10.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup10 ((witnesses.drop 120).take 12)
  decide +kernel
private def exitGroup11 : List Nat := (Es.drop 132).take 12
private theorem groupOK11 : exitGroup11.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup11 ((witnesses.drop 132).take 12)
  decide +kernel
private def exitGroup12 : List Nat := (Es.drop 144).take 12
private theorem groupOK12 : exitGroup12.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup12 ((witnesses.drop 144).take 12)
  decide +kernel
private def exitGroup13 : List Nat := (Es.drop 156).take 12
private theorem groupOK13 : exitGroup13.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup13 ((witnesses.drop 156).take 12)
  decide +kernel
private def exitGroup14 : List Nat := (Es.drop 168).take 12
private theorem groupOK14 : exitGroup14.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup14 ((witnesses.drop 168).take 12)
  decide +kernel
private def exitGroup15 : List Nat := (Es.drop 180).take 12
private theorem groupOK15 : exitGroup15.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup15 ((witnesses.drop 180).take 12)
  decide +kernel
private def exitGroup16 : List Nat := (Es.drop 192).take 12
private theorem groupOK16 : exitGroup16.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup16 ((witnesses.drop 192).take 12)
  decide +kernel
private def exitGroup17 : List Nat := (Es.drop 204).take 12
private theorem groupOK17 : exitGroup17.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup17 ((witnesses.drop 204).take 12)
  decide +kernel
private def exitGroup18 : List Nat := (Es.drop 216).take 12
private theorem groupOK18 : exitGroup18.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup18 ((witnesses.drop 216).take 12)
  decide +kernel
private def exitGroup19 : List Nat := (Es.drop 228).take 12
private theorem groupOK19 : exitGroup19.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup19 ((witnesses.drop 228).take 12)
  decide +kernel
private def exitGroup20 : List Nat := (Es.drop 240).take 12
private theorem groupOK20 : exitGroup20.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup20 ((witnesses.drop 240).take 12)
  decide +kernel
private def exitGroup21 : List Nat := (Es.drop 252).take 12
private theorem groupOK21 : exitGroup21.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup21 ((witnesses.drop 252).take 12)
  decide +kernel
private def exitGroup22 : List Nat := (Es.drop 264).take 12
private theorem groupOK22 : exitGroup22.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup22 ((witnesses.drop 264).take 12)
  decide +kernel
private def exitGroup23 : List Nat := (Es.drop 276).take 12
private theorem groupOK23 : exitGroup23.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup23 ((witnesses.drop 276).take 12)
  decide +kernel
private def exitGroup24 : List Nat := (Es.drop 288).take 12
private theorem groupOK24 : exitGroup24.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup24 ((witnesses.drop 288).take 12)
  decide +kernel
private def exitGroup25 : List Nat := (Es.drop 300).take 12
private theorem groupOK25 : exitGroup25.all admissible = true := by
  apply chosenEnds_sound (ds := D) (bs := [RegA.region, RegB.region, RegD.region]) (cs := Cs) (b := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z)) (c := (fun Z d B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z)) exitGroup25 ((witnesses.drop 300).take 12)
  decide +kernel
theorem ends_ok : (Es.all fun Z => D.any fun d => ([RegA.region, RegB.region, RegD.region].any fun B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun i j => Tammes.Loc.K.gr LocData.inst.T i j) d.2 Z) || Cs.any fun B => regQ 14 CBestHeader.p0.c.M.EL B 100000 7806222 10000000 (fun _ _ => 0) d.2 Z) = true := by
  change ((exitGroup0 ++ exitGroup1 ++ exitGroup2 ++ exitGroup3 ++ exitGroup4 ++ exitGroup5 ++ exitGroup6 ++ exitGroup7 ++ exitGroup8 ++ exitGroup9 ++ exitGroup10 ++ exitGroup11 ++ exitGroup12 ++ exitGroup13 ++ exitGroup14 ++ exitGroup15 ++ exitGroup16 ++ exitGroup17 ++ exitGroup18 ++ exitGroup19 ++ exitGroup20 ++ exitGroup21 ++ exitGroup22 ++ exitGroup23 ++ exitGroup24 ++ exitGroup25).all admissible) = true
  simp only [List.all_append, groupOK0, groupOK1, groupOK2, groupOK3, groupOK4, groupOK5, groupOK6, groupOK7, groupOK8, groupOK9, groupOK10, groupOK11, groupOK12, groupOK13, groupOK14, groupOK15, groupOK16, groupOK17, groupOK18, groupOK19, groupOK20, groupOK21, groupOK22, groupOK23, groupOK24, groupOK25, Bool.true_and]

/-- **Every realization of the triangulation is congruent to the best configuration `X`.** -/
theorem fin (cover : MapQ 14 CBestHeader.p0.c.M.F CBestHeader.p0.c.M.EL ∧ Into (n := 14) (N := 28) L14.h28 c0 CBestHeader.p0.c.M.F CBestHeader.p0.c.M.EL (rootQ CBestHeader.p0.c.M.EL.length) Es) {c : ℝ} (h1 : -1 ≤ c) (cc : c ≤ c0) {X : Fin 14 → V} (r : IsX c X) : SEndL L14.h28 c0 c L14.faces fun Y => CongruentL Y X := by
  have q := cover
  have := ends_cells L14.h28 c0_nonneg c0_lt_one q.1 q.2 (by simp [D]) iso ends_ok (by unfold c0; norm_num) h1 cc (X := X) (fun B hB => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rw [faces_eq]
    rcases hB with rfl | rfl | rfl
    · exact r.regionA
    · exact r.regionB
    · exact r.regionD) (by rw [faces_eq]; exact allCells r)
  rwa [faces_eq] at this
/-- The final hypothesis in `lines14_of_search`, with exactly its quantifiers. -/
theorem search_fin (cover : MapQ 14 CBestHeader.p0.c.M.F CBestHeader.p0.c.M.EL ∧ Into (n := 14) (N := 28) L14.h28 c0 CBestHeader.p0.c.M.F CBestHeader.p0.c.M.EL (rootQ CBestHeader.p0.c.M.EL.length) Es) (c : ℝ) (X : Fin 14 → V) (r : IsX c X) :
    SEndL L14.h28 c0 c L14.faces (fun Y => CongruentL Y X) :=
  fin cover (by linarith [r.c_nonneg]) r.c_le r
end L14.CBestRegions
#print axioms L14.CBestRegions.fin
