import Tammes.DegSat
import Tammes.GeoCliqueP
import L16.T32
import L16.Base
import Lines.PriceHub
import Lines.MainDef

/-! # 16 lines, 32 points: no 17 lines, all degrees between 4 and 7, every 3-cycle of edges is a tile

Four inequalities for tiles with labels at the corners. The labels say whether a vertex is marked, a neighbour of the marked vertex, or neither, and whether its degree is less than 6. -/

namespace L16
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000

/-- weights for "no 34 points" -/
def sat : SatQ := ⟨-30, -32, 2, 0, -2176096, -2332136, 2288786, 816019⟩
/-- a vertex of degree 3 -/
def low : TagData := .of [-159, -246, -241, -256] [-8972750, -17935135, -17560703, -18652545] [[0, 0], [0, 33, 3, 11], [0, 0, 0, 8], [0, 0, 0, 16]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (-20) (980828)
/-- a vertex of degree at least 9 -/
def high : TagData := .of [-512, -398, -389, -413] [-36066258, -28980848, -28344871, -30097966] [[0, 42], [0, 9, 5, 18], [0, 0, 0, 13], [0, 0, 0, 26]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- a vertex of degree 8 and its antipode -/
def eight : TagData := .of [-192, -155, -152, -161] [-13672368, -11296398, -11075632, -11730089] [[0, 13], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] [[0, 2], [0, 2, 1, 4], [0, 0, 0, 3], [0, 0, 0, 9]] 0 0
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -109299), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36424),
  ((-1000, 0, 0, 242), (-1000, 0, 0, 0), (0, 0, 0, 0), -1609744)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (sat.rows ++ (low.rows ++ (high.rows1 ++ (eight.rows1 ++ geoRows)))) = true := by decide +kernel
theorem holds : ∀ r ∈ sat.rows ++ (low.rows ++ (high.rows1 ++ (eight.rows1 ++ geoRows))), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

/-- no 34 points -/
theorem none34 : ∀ X : Fin 34 → V, ¬ Sep c0 X := sat.none c0_nonneg c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (by decide +kernel)
/-- **No 17 lines** -/
theorem none17 : SNoneL 17 c0 := fun X s => none34 (Lines.lift (n := 17) (N := 34) rfl X) (s.lift rfl (by linarith [c0_nonneg]))

variable {T : Atlas 32} {Y : Fin 32 → V} {R g : Fin 32 → Fin 32 → ℝ} {τ : Equiv.Perm (Fin 32)}

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 32) : 4 ≤ (T.nbr v).card :=
  four_le_of_data low (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 17935135) (mU := 6314190) (m := 6500901)
    (by norm_num) (by decide +kernel) H s v

theorem le_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 32) : (T.nbr v).card ≤ 8 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
    (lam := 28980848) (mU := 9998686) (m := 10524771) (k0 := 9) (by decide +kernel) H s v)

theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num

/-- **All degrees are between 4 and 7.** -/
theorem degrees (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin 32) : 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := by
  have a := four_le H.toIsHull s
  have b := le_eight H.toIsHull s
  have c := no_pair_of_degree eight (TagData.of_sym ..) c0_nonneg c0_lt_one c0_two
    (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))))
    (lam := 11296398) (mU := 3953281) (m := 4084776) (lo := 4) (hi := 8) (k := 8) (by decide +kernel) H s (fun v => ⟨a v, b v⟩) v
  have := a v; have := b v
  omega

theorem geo_ok : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))))

theorem cliqueNum : CliqueNumP c0 ((((36424 : ℤ) : ℝ)) / (65536 * ((1 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]

/-- every 3-cycle of edges is a tile -/
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := geo_ok
  simp only [geoRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.cliqueP s (four_le H s) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) cliqueNum

end L16
#print axioms L16.none17
#print axioms L16.degrees
#print axioms L16.clique
