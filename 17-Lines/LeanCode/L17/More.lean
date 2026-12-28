import Lines.DegLink3
import Lines.DegLocal
import Lines.MainDef
import L17.T16
import L17.Base

/-! # 17 lines, 34 points: degrees and the vertices of degree 3

All degrees are between 3 and 9. The neighbours of a vertex of degree 3 have degrees at least 5, and their degrees are one of 22 triples (`tips`). A closed path of three edges is a face or runs
around a vertex of degree 3. -/

namespace L17
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000

/-- a vertex of degree 10 and its antipode -/
def ten : TagData := .of [-512, -398, -391, -412] [-35382448, -28807497, -28293893, -29820706] [[0, 34, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 7]] [[0, 3, 0, 0], [0, 5, 3, 9], [0, 0, 1, 7], [0, 0, 0, 15]] 0 0
/-- a vertex of degree 11 and its antipode -/
def eleven : TagData := .of [-24, 0, 0, 0] [-933612, 0, 0, 0] [[0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] 0 0
/-- degrees 5, 5, 5 and others around a vertex of degree 3 -/
def link555 : HubL where
  far := true
  one := true
  m := 3
  w := [0, -13, -13, -13, -22, -24]
  p := [-1561311, -330021, -330021, -330021, -1569727, -1734437]
  e := [((1, 2, true), 3, 2, -880721), ((1, 3, true), 3, 2, -880721), ((1, 5, false), 2, 0, 0), ((2, 3, true), 3, 2, -880721), ((2, 5, false), 2, 0, 0), ((3, 5, false), 2, 0, 0), ((4, 5, false), 0, 1, 0), ((5, 5, false), 1, 1, 0)]
/-- degrees 5, 8, 9 and others around a vertex of degree 3 -/
def link589 : HubL where
  far := true
  one := true
  m := 3
  w := [-81, -100, -128, -128, -107, -107]
  p := [-4385866, -7143687, -9072730, -9072730, -7744721, -7744721]
  e := [((1, 2, true), 11, 3, 463931), ((1, 3, true), 10, 3, 409077), ((2, 3, true), 27, 0, 167727), ((2, 4, false), 9, 0, 0), ((2, 5, false), 9, 0, 0), ((3, 4, false), 9, 0, 0), ((3, 5, false), 9, 0, 0), ((4, 4, false), 0, 6, 0), ((4, 5, false), 0, 6, 0), ((5, 5, false), 0, 6, 0)]
/-- degrees 6, 8, 9 and others around a vertex of degree 3 -/
def link689 : HubL where
  far := true
  one := true
  m := 3
  w := [-263, -350, -382, -384, -324, -324]
  p := [-15222428, -25317079, -27238745, -27339961, -23451334, -23451334]
  e := [((1, 2, true), 57, 0, 530991), ((1, 3, true), 58, 0, 558507), ((1, 4, false), 0, 8, 0), ((1, 5, false), 0, 8, 0), ((2, 3, true), 82, 0, 724995), ((2, 4, false), 27, 1, 0), ((2, 5, false), 27, 1, 0), ((3, 4, false), 28, 0, 0), ((3, 5, false), 28, 0, 0), ((4, 4, false), 0, 1, 0), ((4, 5, false), 0, 1, 0), ((5, 5, false), 0, 1, 0)]
/-- degrees 7, 7, 9 and others around a vertex of degree 3 -/
def link779 : HubL where
  far := true
  one := true
  m := 3
  w := [-223, -382, -382, -384, -329, -329]
  p := [-9810083, -27350781, -27350781, -27448559, -23813237, -23813237]
  e := [((1, 2, true), 81, 0, 759716), ((1, 3, true), 81, 0, 744878), ((1, 4, false), 27, 0, 0), ((1, 5, false), 27, 0, 0), ((2, 3, true), 81, 0, 744878), ((2, 4, false), 27, 0, 0), ((2, 5, false), 27, 0, 0), ((3, 4, false), 26, 0, 0), ((3, 5, false), 26, 0, 0), ((4, 4, false), 0, 1, 0), ((4, 5, false), 0, 1, 0), ((5, 5, false), 0, 1, 0)]

theorem small16 : small 17 T16.rows = true := by decide +kernel
theorem idx17 : (idx 17).length = lanes 17 := by decide +kernel
theorem grid16 : Grid c0 17 T16.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T16.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 17 T16.rows) (ten.rows1 ++ (eleven.rows1 ++ (geo2 ++ (link555.rows 2 ++ (link589.rows 2 ++ (link689.rows 2 ++ (link779.rows 2))))))) = true := by decide +kernel
theorem holds : ∀ r ∈ ten.rows1 ++ (eleven.rows1 ++ (geo2 ++ (link555.rows 2 ++ (link589.rows 2 ++ (link689.rows 2 ++ (link779.rows 2)))))), Holds c0 r := rows_sound grid16 (small_sound small16) (tbOf_ok idx17 (small_sound small16)) rows_ok
theorem holds34 : ∀ r ∈ Loc34.rows 1 1 0 144894 94364 50530, Holds c0 r := DegSlow.any_sound grid16 (by decide +kernel)

variable {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} {τ : Equiv.Perm (Fin 34)}

theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem geo_ok : ∀ r ∈ geo2, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))

/-- **All degrees are between 3 and 9.** -/
theorem degrees (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin 34) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9 := by
  have a (v) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11 := ⟨H.reg.degree v, le_eleven geo_ok H.toIsHull s v⟩
  have b := no_pair_of_degree ten (TagData.of_sym ..) c0_nonneg c0_lt_one c0_two (fun r h => holds r (List.mem_append_left _ h)) (lam := 28807497) (mU := 8958580) (m := 9272984) (lo := 3) (hi := 11) (k := 10)
    (by decide +kernel) H s a v
  have c := no_pair_of_degree eleven (TagData.of_sym ..) c0_nonneg c0_lt_one c0_two (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 0) (mU := 0) (m := 0) (lo := 3) (hi := 11)
    (k := 11) (by decide +kernel) H s a v
  have := a v
  omega

/-- a vertex of degree 3 has no neighbour of degree 4 -/
theorem no34 (H : IsHull T c0 Y R g) (s : Sep c0 Y) {C P : Fin 34} (c : (T.nbr C).card = 3) (p : (T.nbr P).card = 4) : ¬ T.edge C P :=
  no34_of c0_lt_one (by norm_num) holds34 (by norm_num) H s c p
/-- the neighbours of a vertex of degree 3 have degrees at least 5 -/
theorem ge5 (H : IsHull T c0 Y R g) (s : Sep c0 Y) {z v : Fin 34} (h3 : (T.nbr z).card = 3) (e : T.edge z v) : 5 ≤ (T.nbr v).card := ge_five (by norm_num) H (no34 H s) h3 e
/-- closed paths of three edges -/
theorem clique3 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (x u y : Fin 34) : T.edge x u → T.edge u y → T.edge y x →
    T.Tri x u y ∨ T.Tri y u x ∨ (∃ w, IsHull.Link3 T x u y w) ∨ ∃ w, IsHull.Link3 T y u x w :=
  clique3_of c0_nonneg c0_lt_one c0_two (by norm_num) geo_ok H s (no34 H s) x u y

/-- the degrees of the neighbours of a vertex of degree 3 that are not excluded -/
def tips : List (ℕ × ℕ × ℕ) := [(5, 5, 6), (5, 5, 7), (5, 5, 8), (5, 5, 9), (5, 6, 6), (5, 6, 7), (5, 6, 8), (5, 6, 9), (5, 7, 7), (5, 7, 8), (5, 7, 9), (5, 8, 8), (6, 6, 6), (6, 6, 7), (6, 6, 8), (6, 6, 9), (6, 7, 7), (6, 7, 8), (6, 7, 9), (6, 8, 8), (7, 7, 7), (7, 7, 8)]
/-- the inequalities with `λ` and the bound for the other vertices -/
def linkL : List (HubL × ℤ × ℤ) := [(link555, 1734437, 524024), (link589, 7744721, 2408414), (link689, 23451334, 7292943), (link779, 23813238, 7405484)]
/-- **The degrees around a vertex of degree 3** -/
theorem tip (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {z : Fin 34} (h3 : (T.nbr z).card = 3) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr z = {A, B, C} ∧ ((T.nbr A).card, (T.nbr B).card, (T.nbr C).card) ∈ tips := by
  refine links c0_nonneg c0_lt_one c0_two (by norm_num) linkL (lo := 3) (hi := 9) (low := 5) tips (by decide +kernel) ?_ (by decide +kernel) H s (degrees H s) h3 fun v e => ge5 H.toIsHull s h3 e
  simp only [linkL, List.forall_mem_cons]
  exact ⟨fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))), fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))), fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))))), fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))))), fun _ h => absurd h (by simp)⟩

end L17
#print axioms L17.degrees
#print axioms L17.clique3
#print axioms L17.tip
