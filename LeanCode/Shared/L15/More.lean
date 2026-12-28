import Tammes.DegSat
import Tammes.GeoCliqueP
import Shared.L15.T32
import Shared.L15.Base
import Lines.PriceHub
import Lines.DegLab
import Lines.MainDef

/-! # 15 lines, 30 points: no 16 lines, all degrees between 4 and 8, every 3-cycle of edges is a tile

Five inequalities for tiles with labels at the corners. The labels say whether a vertex is marked, a neighbour of a marked vertex, or neither, and how many neighbours it has. -/

namespace L15
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000

/-- weights for "no 32 points" -/
def sat : SatQ := ⟨-240, -256, 17, 0, -17535328, -18696151, 17911869, 6762537⟩
/-- a vertex of degree at least 10 -/
def high : TagData := .of [-256, -172, -168, -179] [-17156735, -12555655, -12272621, -13074713] [[0, 22], [0, 4, 2, 8], [0, 0, 0, 6], [0, 0, 0, 12]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] 0 0
/-- a vertex of degree 9 and its antipode -/
def nine : TagData := .of [-128, -100, -97, -104] [-9018476, -7306196, -7072381, -7591754] [[0, 9, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 3]] [[0, 1, 0, 0], [0, 2, 1, 3], [0, 0, 0, 2], [0, 0, 0, 4]] 0 0
/-- a vertex of degree 3 and its antipode -/
def three : HubL where
  far := true
  m := 2
  w := [-46, -90, -92, -90, -96]
  p := [-1425895, -6542548, -6707258, -6574619, -7008500]
  e := [((1, 1, false), 0, 1, 0), ((1, 1, true), 23, 1, 366502), ((1, 2, false), 0, 1, 0), ((1, 2, true), 10, 6, 101262), ((1, 3, false), 0, 1, 0), ((1, 4, false), 0, 2, 0), ((2, 2, false), 1, 1, 0), ((2, 2, true), 9, 6, -30323), ((2, 3, false), 0, 1, 0), ((2, 4, false), 4, 0, 0), ((3, 4, false), 0, 2, 0), ((4, 4, false), 4, 2, 0)]
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -109577), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36517),
  ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36517)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (sat.rows ++ (high.rows1 ++ (nine.rows1 ++ (three.rows 2 ++ geoRows)))) = true := by decide +kernel
theorem holds : ∀ r ∈ sat.rows ++ (high.rows1 ++ (nine.rows1 ++ (three.rows 2 ++ geoRows))), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

/-- no 32 points -/
theorem none32 : ∀ X : Fin 32 → V, ¬ Sep c0 X := sat.none c0_nonneg c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (by decide +kernel)
/-- **No 16 lines** -/
theorem none16 : SNoneL 16 c0 := fun X s => none32 (Lines.lift (n := 16) (N := 32) rfl X) (s.lift rfl (by linarith [c0_nonneg]))

variable {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ} {τ : Equiv.Perm (Fin 30)}

theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num

/-- **All degrees are between 4 and 8.** -/
theorem degrees (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin 30) : 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8 := by
  have a (v) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9 := ⟨H.reg.degree v, Nat.lt_succ_iff.mp
    (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 12555655) (mU := 4508651) (m := 4740574) (k0 := 10)
      (by decide +kernel) H.toIsHull s v)⟩
  have b := no_pair_of_degree nine (TagData.of_sym ..) c0_nonneg c0_lt_one c0_two
    (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
    (lam := 7306197) (mU := 2659685) (m := 2725936) (lo := 3) (hi := 9) (k := 9) (by decide +kernel) H s a v
  have c := three.no_three c0_nonneg c0_lt_one c0_two (by norm_num) (lam := 6707259) (mU := 2360256) (M := 2520611) (lo := 3) (hi := 9) (by decide +kernel)
    (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))) H s a v
  have := a v
  omega

theorem geo_ok : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))))

theorem cliqueNum : CliqueNumP c0 ((((36517 : ℤ) : ℝ)) / (65536 * ((1 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]

/-- every 3-cycle of edges is a tile -/
theorem clique (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := geo_ok
  simp only [geoRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.toIsHull.cliqueP s (fun v => (degrees H s v).1) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) cliqueNum

end L15
#print axioms L15.none16
#print axioms L15.degrees
#print axioms L15.clique
