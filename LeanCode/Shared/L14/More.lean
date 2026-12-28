import Lines.DegLink3
import Lines.DegLocal
import Lines.MainDef
import Shared.L14.T16
import Shared.L14.Base

/-! # 14 lines, 28 points: degrees and the vertices of degree 3

All degrees are between 3 and 9. The neighbours of a vertex of degree 3 have degrees at least 5, and their degrees are one of 18 triples (`tips`). A closed path of three edges is a face or runs
around a vertex of degree 3. -/

namespace L14
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000

/-- a vertex of degree 10 and its antipode -/
def ten : TagData := .of [-32, -23, -23, -24] [-2199990, -1681162, -1681162, -1756732] [[0, 3, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1]] [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1]] 0 0
/-- a vertex of degree 11 and its antipode -/
def eleven : TagData := .of [-16, 0, 0, 0] [-629872, 0, 0, 0] [[0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] 0 0
/-- degrees 5, 5, 5 and others around a vertex of degree 3 -/
def link555 : HubL where
  far := true
  one := true
  m := 3
  w := [0, -26, -26, -26, -44, -48]
  p := [-3044498, -728794, -728794, -728794, -3183844, -3513264]
  e := [((1, 2, true), 6, 4, -1791324), ((1, 3, true), 6, 4, -1791324), ((1, 4, false), 0, 1, 0), ((1, 5, false), 4, 0, 0), ((2, 3, true), 6, 4, -1791324), ((2, 4, false), 0, 1, 0), ((2, 5, false), 4, 0, 0), ((3, 4, false), 0, 1, 0), ((3, 5, false), 4, 0, 0), ((4, 4, false), 0, 1, 0), ((4, 5, false), 0, 3, 0), ((5, 5, false), 3, 2, 0)]
/-- degrees 5, 7, 9 and others around a vertex of degree 3 -/
def link579 : HubL where
  far := true
  one := true
  m := 3
  w := [-113, -145, -179, -192, -154, -155]
  p := [-5757930, -10566455, -13002286, -13699709, -11272478, -11345671]
  e := [((1, 2, true), 33, 0, 1081448), ((1, 3, true), 19, 4, 601755), ((2, 3, true), 41, 0, 319496), ((2, 4, false), 3, 8, 0), ((2, 5, false), 12, 1, 0), ((3, 4, false), 17, 0, 0), ((3, 5, false), 17, 0, 0), ((4, 4, false), 0, 8, 0), ((4, 5, false), 0, 8, 0), ((5, 5, false), 0, 11, 0)]
/-- degrees 5, 8, 8 and others around a vertex of degree 3 -/
def link588 : HubL where
  far := true
  one := true
  m := 3
  w := [-14, -19, -24, -24, -20, -20]
  p := [-657186, -1388480, -1734114, -1734114, -1463958, -1463958]
  e := [((1, 2, true), 2, 1, 93405), ((1, 3, true), 2, 1, 93405), ((2, 3, true), 6, 0, 56747), ((2, 4, false), 2, 0, 0), ((2, 5, false), 2, 0, 0), ((3, 4, false), 2, 0, 0), ((3, 5, false), 2, 0, 0), ((4, 4, false), 0, 1, 0), ((4, 5, false), 0, 1, 0), ((5, 5, false), 0, 1, 0)]
/-- degrees 6, 7, 9 and others around a vertex of degree 3 -/
def link679 : HubL where
  far := true
  one := true
  m := 3
  w := [-152, -234, -236, -256, -206, -206]
  p := [-7616785, -17115903, -17221436, -18304750, -15078786, -15078786]
  e := [((1, 2, true), 59, 0, 867339), ((1, 3, true), 51, 0, 496729), ((1, 4, false), 0, 11, 0), ((1, 5, false), 0, 11, 0), ((2, 3, true), 53, 0, 561605), ((2, 4, false), 13, 2, 0), ((2, 5, false), 13, 2, 0), ((3, 4, false), 22, 0, 0), ((3, 5, false), 22, 0, 0), ((4, 4, false), 0, 1, 0), ((4, 5, false), 0, 1, 0), ((5, 5, false), 0, 1, 0)]
/-- degrees 6, 8, 8 and others around a vertex of degree 3 -/
def link688 : HubL where
  far := true
  one := true
  m := 3
  w := [-147, -242, -256, -256, -218, -218]
  p := [-6492692, -17713886, -18592571, -18592571, -15957162, -15957162]
  e := [((1, 2, true), 55, 0, 561391), ((1, 3, true), 55, 0, 561391), ((1, 4, false), 0, 8, 0), ((1, 5, false), 0, 8, 0), ((2, 3, true), 66, 0, 681611), ((2, 4, false), 20, 0, 0), ((2, 5, false), 20, 0, 0), ((3, 4, false), 20, 0, 0), ((3, 5, false), 20, 0, 0), ((4, 4, false), 0, 1, 0), ((4, 5, false), 0, 1, 0), ((5, 5, false), 0, 1, 0)]

theorem small16 : small 17 T16.rows = true := by decide +kernel
theorem idx17 : (idx 17).length = lanes 17 := by decide +kernel
theorem grid16 : Grid c0 17 T16.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T16.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 17 T16.rows) (ten.rows1 ++ (eleven.rows1 ++ (geo2 ++ (link555.rows 2 ++ (link579.rows 2 ++ (link588.rows 2 ++ (link679.rows 2 ++ (link688.rows 2)))))))) = true := by decide +kernel
theorem holds : ∀ r ∈ ten.rows1 ++ (eleven.rows1 ++ (geo2 ++ (link555.rows 2 ++ (link579.rows 2 ++ (link588.rows 2 ++ (link679.rows 2 ++ (link688.rows 2))))))), Holds c0 r := rows_sound grid16 (small_sound small16) (tbOf_ok idx17 (small_sound small16)) rows_ok
theorem holds34 : ∀ r ∈ Loc34.rows 3 2 (-1) 439650 154460 190377, Holds c0 r := DegSlow.any_sound grid16 (by decide +kernel)

variable {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ} {τ : Equiv.Perm (Fin 28)}

theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem geo_ok : ∀ r ∈ geo2, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))

/-- **All degrees are between 3 and 9.** -/
theorem degrees (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin 28) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9 := by
  have a (v) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11 := ⟨H.reg.degree v, le_eleven geo_ok H.toIsHull s v⟩
  have b := no_pair_of_degree ten (TagData.of_sym ..) c0_nonneg c0_lt_one c0_two (fun r h => holds r (List.mem_append_left _ h)) (lam := 1681162) (mU := 616149) (m := 616149) (lo := 3) (hi := 11) (k := 10)
    (by decide +kernel) H s a v
  have c := no_pair_of_degree eleven (TagData.of_sym ..) c0_nonneg c0_lt_one c0_two (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 0) (mU := 0) (m := 0) (lo := 3) (hi := 11)
    (k := 11) (by decide +kernel) H s a v
  have := a v
  omega

/-- a vertex of degree 3 has no neighbour of degree 4 -/
theorem no34 (H : IsHull T c0 Y R g) (s : Sep c0 Y) {C P : Fin 28} (c : (T.nbr C).card = 3) (p : (T.nbr P).card = 4) : ¬ T.edge C P :=
  no34_of c0_lt_one (by norm_num) holds34 (by norm_num) H s c p
/-- the neighbours of a vertex of degree 3 have degrees at least 5 -/
theorem ge5 (H : IsHull T c0 Y R g) (s : Sep c0 Y) {z v : Fin 28} (h3 : (T.nbr z).card = 3) (e : T.edge z v) : 5 ≤ (T.nbr v).card := ge_five (by norm_num) H (no34 H s) h3 e
/-- closed paths of three edges -/
theorem clique3 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (x u y : Fin 28) : T.edge x u → T.edge u y → T.edge y x →
    T.Tri x u y ∨ T.Tri y u x ∨ (∃ w, IsHull.Link3 T x u y w) ∨ ∃ w, IsHull.Link3 T y u x w :=
  clique3_of c0_nonneg c0_lt_one c0_two (by norm_num) geo_ok H s (no34 H s) x u y

/-- the degrees of the neighbours of a vertex of degree 3 that are not excluded -/
def tips : List (ℕ × ℕ × ℕ) := [(5, 5, 6), (5, 5, 7), (5, 5, 8), (5, 5, 9), (5, 6, 6), (5, 6, 7), (5, 6, 8), (5, 6, 9), (5, 7, 7), (5, 7, 8), (6, 6, 6), (6, 6, 7), (6, 6, 8), (6, 6, 9), (6, 7, 7), (6, 7, 8), (7, 7, 7), (7, 7, 8)]
/-- the inequalities with `λ` and the bound for the other vertices -/
def linkL : List (HubL × ℤ × ℤ) := [(link555, 3513264, 1314389), (link579, 11299862, 4248919), (link588, 1463958, 548250), (link679, 15078786, 5647091), (link688, 15957162, 5976048)]
/-- **The degrees around a vertex of degree 3** -/
theorem tip (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {z : Fin 28} (h3 : (T.nbr z).card = 3) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr z = {A, B, C} ∧ ((T.nbr A).card, (T.nbr B).card, (T.nbr C).card) ∈ tips := by
  refine links c0_nonneg c0_lt_one c0_two (by norm_num) linkL (lo := 3) (hi := 9) (low := 5) tips (by decide +kernel) ?_ (by decide +kernel) H s (degrees H s) h3 fun v e => ge5 H.toIsHull s h3 e
  simp only [linkL, List.forall_mem_cons]
  exact ⟨fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))), fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))), fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))))), fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))))), fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))))))), fun _ h => absurd h (by simp)⟩

end L14
#print axioms L14.degrees
#print axioms L14.clique3
#print axioms L14.tip
