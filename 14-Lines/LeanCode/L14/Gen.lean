import L14.SrA01
import L14.SrA02
import L14.SrA03
import L14.SrA04
import L14.SrA05
import L14.SrA07
import L14.SrA08
import L14.SrA09
import L14.SrA13
import L14.SrA14
import L14.SrA16
import L14.SrA18
import L14.SrF01
import L14.NgA01
import L14.NgA02
import L14.NgA03
import L14.NgA04
import L14.NgA05
import L14.NgA07
import L14.NgA08
import L14.NgA09
import L14.NgA13
import L14.NgA14
import L14.NgA16
import L14.NgA18
import L14.GenL
import L14.Classes
import Shared.L14.Facts
import Lines.CertPairEnd
import L14.Main

/-! # 14 lines: the search

`search`: a triangulation of the hull of 14 lines with coherence at most `c0` is the one of the best configuration or one of the maps of L14/GenL.lean. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L14.Gen
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
variable {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ}

/-- the list `l` with `x` at the place `w` -/
def ins (l : List ℕ) (w x : ℕ) : List ℕ := l.take w ++ x :: l.drop w
theorem mem_ins {l : List ℕ} {w x F : ℕ} (m : F ∈ ins l w x) : F = x ∨ F ∈ l := by
  rw [ins, List.mem_append, List.mem_cons] at m
  rcases m with m | m | m
  · exact Or.inr (List.mem_of_mem_take m)
  · exact Or.inl m
  · exact Or.inr (List.mem_of_mem_drop m)
/-- the maps of all classes are the best and `GenL.left` -/
theorem maps_eq : (List.range 2498).map (mapF 14 SrF.M) ++ [135859021440245256487080143867760542067081265762702107380754734090540035804339717968441115771416337276875580385582490246550475867476507775040, 145350853060685790568688815450965240997306599728438170743477717614607637318939728633103604619808860899929222820954583793819314050885916577856, 145350853060853656477047736174385798348032306978804451893482900838250092755425213328736757414239029395316875858066707274155329283879807766592, 136047909363525007154672887255951574592225809336765935483438982244248145854432224422956323621522249042829508122442455250301896654742454554688, 312073076353004250590393596916647930663168611736112815346616987105565550682323654838583202800625728874466406738465971662690809498796470325312, 136044363884551696681420682351377556929411352657760306311506692362921392857308326671672220586821691956248537684546024084028729587408807415872, 314678111754609926925563027252958737099241220061001248688166885834420868407493916482049297929791632020310894688057375688130314849004854202432, 145350853060853659802943300929496686351168374317150994793003390659970216830974798730322168803956389489663405052305936009528924245927204507712, 314670069673508631109006742983588981839453515324740756015328081638782250214955339944344146671612263859416163199740039139966801360834256719936, 326400475845590679217887253850005649796411233752463058872956154101322625912189716208629536275034657125110495795790034076460784012003106639936, 302764405240605722959440817062297199759803270629316699085659304291779825833520574475792214115748464522001093506221933237062912618814819553344, 323603610363214735012001970111752340251833695425302099792544756385400524732631543548580649067593190984885570742839118617322876846728129040448, 323603610363214736468423605006786643386855589152055096843868488451384996121335984466291360190729293157848428455220363964275921844905529331776, 147952846259123610813102283282600981314443944775254810894646940466095861731792715176139575512299177980027667907677008519186800774477372215360, 147952846256318365602951422552563414647751622180517709693304010041001473227844561699753406938759629900011480039772897708479228101597880930368, 314675838254400045561144021612203234481446786382635186436980422693553613597600084080956902847507456943083554265748070489239846766411379658816, 124136520357717327801208826540875272677962292738306745344192774053633254901200414522779846022769645793710648744970904831411458812334946930752, 124136520357717331230458926150468852813500297653816280415816935791946850046554481924161267105240112523498077166409571428668454375976245153856, 145350853060853656477013180102706468204690183494037518788426041064406494663254810587289336488644213153834398650233099110416790609074398974016] = ins GenL.left 2500 GenL.win := by decide +kernel
abbrev Goal (T : Atlas 28) : Prop := ∃ F, ((F = GenL.win) ∨ F ∈ GenL.left) ∧ ∃ σ, Comm h28 σ ∧ Shows T σ (full h28 (triQ 28 14 F))
theorem mem_maps {F : ℕ} (m : F ∈ (List.range 2498).map (mapF 14 SrF.M) ++ [135859021440245256487080143867760542067081265762702107380754734090540035804339717968441115771416337276875580385582490246550475867476507775040, 145350853060685790568688815450965240997306599728438170743477717614607637318939728633103604619808860899929222820954583793819314050885916577856, 145350853060853656477047736174385798348032306978804451893482900838250092755425213328736757414239029395316875858066707274155329283879807766592, 136047909363525007154672887255951574592225809336765935483438982244248145854432224422956323621522249042829508122442455250301896654742454554688, 312073076353004250590393596916647930663168611736112815346616987105565550682323654838583202800625728874466406738465971662690809498796470325312, 136044363884551696681420682351377556929411352657760306311506692362921392857308326671672220586821691956248537684546024084028729587408807415872, 314678111754609926925563027252958737099241220061001248688166885834420868407493916482049297929791632020310894688057375688130314849004854202432, 145350853060853659802943300929496686351168374317150994793003390659970216830974798730322168803956389489663405052305936009528924245927204507712, 314670069673508631109006742983588981839453515324740756015328081638782250214955339944344146671612263859416163199740039139966801360834256719936, 326400475845590679217887253850005649796411233752463058872956154101322625912189716208629536275034657125110495795790034076460784012003106639936, 302764405240605722959440817062297199759803270629316699085659304291779825833520574475792214115748464522001093506221933237062912618814819553344, 323603610363214735012001970111752340251833695425302099792544756385400524732631543548580649067593190984885570742839118617322876846728129040448, 323603610363214736468423605006786643386855589152055096843868488451384996121335984466291360190729293157848428455220363964275921844905529331776, 147952846259123610813102283282600981314443944775254810894646940466095861731792715176139575512299177980027667907677008519186800774477372215360, 147952846256318365602951422552563414647751622180517709693304010041001473227844561699753406938759629900011480039772897708479228101597880930368, 314675838254400045561144021612203234481446786382635186436980422693553613597600084080956902847507456943083554265748070489239846766411379658816, 124136520357717327801208826540875272677962292738306745344192774053633254901200414522779846022769645793710648744970904831411458812334946930752, 124136520357717331230458926150468852813500297653816280415816935791946850046554481924161267105240112523498077166409571428668454375976245153856, 145350853060853656477013180102706468204690183494037518788426041064406494663254810587289336488644213153834398650233099110416790609074398974016]) : (F = GenL.win) ∨ F ∈ GenL.left := by
  rw [maps_eq] at m
  rcases mem_ins m with e | m
  · exact Or.inl e
  exact Or.inr m
theorem inA : ((List.range 65).all fun m => (Nat.beq (mapF 14 SrA.M m) GenL.win) || GenL.left.any (Nat.beq (mapF 14 SrA.M m))) = true := by decide +kernel
theorem ofA (x : SrA.Goal T) : Goal T := by
  obtain ⟨m, hm, σ, a, b⟩ := x
  have := List.all_eq_true.mp inA m (List.mem_range.mpr hm)
  rw [Bool.or_eq_true, List.any_eq_true] at this
  rcases this with e | ⟨F, hF, e⟩
  · exact ⟨_, Or.inl (Nat.eq_of_beq_eq_true e), σ, a, b⟩
  · exact ⟨_, Or.inr (Nat.eq_of_beq_eq_true e ▸ hF), σ, a, b⟩
theorem ofF (x : SrF.Goal T) : Goal T := by
  obtain ⟨m, hm, σ, a, b⟩ := x
  have := List.mem_map.mpr ⟨m, List.mem_range.mpr hm, (rfl : mapF 14 SrF.M m = _)⟩
  exact ⟨_, mem_maps (by simp only [List.mem_append]; tauto), σ, a, b⟩

theorem al {P : List ℕ → Prop} {a : List ℕ} {l : List (List ℕ)} (p : P a) (q : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := List.forall_mem_cons.mpr ⟨p, q⟩
/-- every class -/
theorem each (H : IsHullA (tau h28) T c0 Y R g) (s : Sep c0 Y) (K : Known T) : ∀ l ∈ Cl.keep, Deg T 3 l → Goal T :=
  al (fun D => ofA (SrA01.c29 H s K (D.isClass (by decide)) (L14.NgA01.tab29 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA05.c2 H s K (D.isClass (by decide)) (L14.NgA05.tab2 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA14.c1 H s K (D.isClass (by decide)) (L14.NgA14.tab1 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA08.c1 H s K (D.isClass (by decide)) (L14.NgA08.tab1 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA13.c1 H s K (D.isClass (by decide)) (L14.NgA13.tab1 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA18.c1 H s K (D.isClass (by decide)) (L14.NgA18.tab1 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA05.c3 H s K (D.isClass (by decide)) (L14.NgA05.tab3 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA02.c4 H s K (D.isClass (by decide)) (L14.NgA02.tab4 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA16.c1 H s K (D.isClass (by decide)) (L14.NgA16.tab1 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA09.c2 H s K (D.isClass (by decide)) (L14.NgA09.tab2 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA07.c2 H s K (D.isClass (by decide)) (L14.NgA07.tab2 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA04.c4 H s K (D.isClass (by decide)) (L14.NgA04.tab4 H s (D.isClass (by decide))))) <|
  al (fun D => ofF (SrF01.c1 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c2 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c3 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c4 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c5 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c6 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c7 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c8 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c9 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c10 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c11 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c12 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c13 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c14 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c15 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c16 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c17 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c18 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c19 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c20 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c21 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c22 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c23 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c24 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c25 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c26 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c27 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c28 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c29 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c30 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c31 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c32 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c33 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c34 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c35 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c36 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c37 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c38 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c39 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c40 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c41 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c42 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c43 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c44 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c45 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c46 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c47 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c48 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c49 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c50 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c51 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c52 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c53 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c54 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c55 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c56 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c57 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c58 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c59 H s K (D.isClass (by decide)))) <|
  al (fun D => ofF (SrF01.c60 H s K (D.isClass (by decide)))) <|
  al (fun D => ofA (SrA01.c9 H s K (D.isClass (by decide)) (L14.NgA01.tab9 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c6 H s K (D.isClass (by decide)) (L14.NgA01.tab6 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c17 H s K (D.isClass (by decide)) (L14.NgA01.tab17 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c13 H s K (D.isClass (by decide)) (L14.NgA01.tab13 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c32 H s K (D.isClass (by decide)) (L14.NgA01.tab32 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c30 H s K (D.isClass (by decide)) (L14.NgA01.tab30 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c4 H s K (D.isClass (by decide)) (L14.NgA01.tab4 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c31 H s K (D.isClass (by decide)) (L14.NgA01.tab31 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c10 H s K (D.isClass (by decide)) (L14.NgA01.tab10 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c8 H s K (D.isClass (by decide)) (L14.NgA01.tab8 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c21 H s K (D.isClass (by decide)) (L14.NgA01.tab21 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c14 H s K (D.isClass (by decide)) (L14.NgA01.tab14 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA02.c2 H s K (D.isClass (by decide)) (L14.NgA02.tab2 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c34 H s K (D.isClass (by decide)) (L14.NgA01.tab34 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c5 H s K (D.isClass (by decide)) (L14.NgA01.tab5 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA03.c1 H s K (D.isClass (by decide)) (L14.NgA03.tab1 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c23 H s K (D.isClass (by decide)) (L14.NgA01.tab23 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA03.c3 H s K (D.isClass (by decide)) (L14.NgA03.tab3 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA02.c6 H s K (D.isClass (by decide)) (L14.NgA02.tab6 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c33 H s K (D.isClass (by decide)) (L14.NgA01.tab33 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c3 H s K (D.isClass (by decide)) (L14.NgA01.tab3 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c18 H s K (D.isClass (by decide)) (L14.NgA01.tab18 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c15 H s K (D.isClass (by decide)) (L14.NgA01.tab15 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c35 H s K (D.isClass (by decide)) (L14.NgA01.tab35 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA03.c2 H s K (D.isClass (by decide)) (L14.NgA03.tab2 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c36 H s K (D.isClass (by decide)) (L14.NgA01.tab36 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c1 H s K (D.isClass (by decide)) (L14.NgA01.tab1 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c28 H s K (D.isClass (by decide)) (L14.NgA01.tab28 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c27 H s K (D.isClass (by decide)) (L14.NgA01.tab27 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA02.c3 H s K (D.isClass (by decide)) (L14.NgA02.tab3 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c7 H s K (D.isClass (by decide)) (L14.NgA01.tab7 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c26 H s K (D.isClass (by decide)) (L14.NgA01.tab26 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c2 H s K (D.isClass (by decide)) (L14.NgA01.tab2 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c11 H s K (D.isClass (by decide)) (L14.NgA01.tab11 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c22 H s K (D.isClass (by decide)) (L14.NgA01.tab22 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c20 H s K (D.isClass (by decide)) (L14.NgA01.tab20 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c16 H s K (D.isClass (by decide)) (L14.NgA01.tab16 H s (D.isClass (by decide))))) <|
  al (fun D => ofA (SrA01.c19 H s K (D.isClass (by decide)) (L14.NgA01.tab19 H s (D.isClass (by decide))))) <|
  fun _ m => absurd m (List.not_mem_nil)

/-- the reference triangulation `L14.half` as a numeral -/
def G : ℕ := 326208553481708314288904241748243133487382293513202317517417672798761825612155967743439417316475222837384387061763629330732217508060045803712
theorem G_half : triQ 28 14 G = half := by decide +kernel
theorem faces_eq : full h28 (triQ 28 14 G) = faces := by rw [G_half]; rfl
theorem iso : isoQ 14 GenL.win G GenL.V GenL.W = true := by decide +kernel

theorem shown (H : IsHullA (tau h28) T c0 Y R g) {F G V W : ℕ} (e : isoQ 14 F G V W = true) {f : List (Triple 28)} (hf : full h28 (triQ 28 14 G) = f) {σ : Equiv.Perm (Fin 28)} (a : Comm h28 σ)
    (b : Shows T σ (full h28 (triQ 28 14 F))) : ∃ σ, Comm h28 σ ∧ (Shows T σ f ∨ Shows T.flip σ f) := by
  obtain ⟨ρ, c, _, m1, m2⟩ := isoQ_sound h28 e
  refine ⟨ρ.symm.trans σ, c.symm.trans a, ?_⟩
  rw [← hf]
  exact Tammes.CertK.Shows.iso H.toIsHull.reg b (by rw [full_len, full_len]) (Or.inl ⟨by simpa using m2, by simpa using m1⟩)

/-- **The search**: every hull of 14 lines with coherence at most `c0` has the triangulation of the best configuration or one of the others. -/
theorem search : SSearchL h28 c0 Known (faces :: GenL.left.map fun F => full h28 (triQ 28 14 F)) := by
  intro X T R g hX H K
  have s := hX.lift h28 (by linarith [c0_nonneg])
  obtain ⟨l, m, D⟩ := classes H s
  obtain ⟨F, hF, σ, a, b⟩ := each H s K l m D
  rcases hF with e | hF
  · subst e
    obtain ⟨σ, a, b⟩ := shown H iso faces_eq a b
    exact ⟨faces, by simp, σ, a, b⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨F, hF, rfl⟩), σ, a, Or.inl b⟩
end L14.Gen
end
#print axioms L14.Gen.search
