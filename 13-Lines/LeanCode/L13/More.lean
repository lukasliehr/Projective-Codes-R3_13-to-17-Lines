import Lines.DegLink3
import Lines.DegLocal
import Lines.MainDef
import L13.T16
import L13.Base

/-! # 13 lines, 26 points: degrees and the vertices of degree 3

All degrees are between 3 and 9. The neighbours of a vertex of degree 3 have degrees at least 5, and their degrees are one of 20 triples (`tips`). A closed path of three edges is a face or runs
around a vertex of degree 3. -/

namespace L13
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000

/-- a vertex of degree 10 and its antipode -/
def ten : TagData := .of [-128, -92, -89, -96] [-8858960, -6760710, -6524593, -7044350] [[0, 11, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 3]] [[0, 1, 0, 0], [0, 2, 1, 3], [0, 0, 0, 2], [0, 0, 0, 4]] 0 0
/-- a vertex of degree 11 and its antipode -/
def eleven : TagData := .of [-16, 0, 0, 0] [-642824, 0, 0, 0] [[0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] 0 0
/-- degrees 5, 5, 5 and others around a vertex of degree 3 -/
def link555 : HubL where
  far := true
  one := true
  m := 3
  w := [0, -14, -14, -14, -22, -24]
  p := [-1212401, -501936, -501936, -501936, -1598885, -1763595]
  e := [((1, 2, true), 3, 2, -766911), ((1, 3, true), 3, 2, -766911), ((1, 5, false), 2, 0, 0), ((2, 3, true), 3, 2, -766911), ((2, 5, false), 2, 0, 0), ((3, 5, false), 2, 0, 0), ((4, 4, false), 0, 1, 0), ((4, 5, false), 0, 1, 0), ((5, 5, false), 2, 1, 0)]
/-- degrees 5, 7, 9 and others around a vertex of degree 3 -/
def link579 : HubL where
  far := true
  one := true
  m := 3
  w := [-149, -187, -237, -256, -200, -200]
  p := [-7618632, -13737573, -17277555, -18298287, -14697184, -14697184]
  e := [((1, 2, true), 45, 0, 1513770), ((1, 3, true), 28, 5, 979462), ((2, 3, true), 58, 0, 516315), ((2, 4, false), 11, 8, 0), ((2, 5, false), 18, 1, 0), ((3, 4, false), 23, 1, 0), ((3, 5, false), 23, 1, 0), ((4, 4, false), 0, 13, 0), ((4, 5, false), 0, 14, 0), ((5, 5, false), 0, 15, 0)]
/-- degrees 6, 7, 9 and others around a vertex of degree 3 -/
def link679 : HubL where
  far := true
  one := true
  m := 3
  w := [-148, -230, -235, -256, -203, -203]
  p := [-7267797, -16901761, -17228664, -18372472, -14917657, -14917657]
  e := [((1, 2, true), 63, 0, 935530), ((1, 3, true), 53, 0, 539659), ((1, 4, false), 0, 10, 0), ((1, 5, false), 0, 10, 0), ((2, 3, true), 57, 0, 588206), ((2, 4, false), 15, 2, 0), ((2, 5, false), 15, 2, 0), ((3, 4, false), 24, 0, 0), ((3, 5, false), 24, 0, 0), ((4, 4, false), 0, 1, 0), ((4, 5, false), 0, 1, 0), ((5, 5, false), 0, 1, 0)]

theorem small16 : small 17 T16.rows = true := by decide +kernel
theorem idx17 : (idx 17).length = lanes 17 := by decide +kernel
theorem grid16 : Grid c0 17 T16.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T16.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 17 T16.rows) (ten.rows1 ++ (eleven.rows1 ++ (geo2 ++ (link555.rows 2 ++ (link579.rows 2 ++ (link679.rows 2)))))) = true := by decide +kernel
theorem holds : ∀ r ∈ ten.rows1 ++ (eleven.rows1 ++ (geo2 ++ (link555.rows 2 ++ (link579.rows 2 ++ (link679.rows 2))))), Holds c0 r := rows_sound grid16 (small_sound small16) (tbOf_ok idx17 (small_sound small16)) rows_ok
theorem holds34 : ∀ r ∈ Loc34.rows 3 2 (-1) 441402 154401 190447, Holds c0 r := DegSlow.any_sound grid16 (by decide +kernel)

variable {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ} {τ : Equiv.Perm (Fin 26)}

theorem c0_two : 1 ≤ 2 * c0 ^ 2 := by unfold c0; norm_num
theorem geo_ok : ∀ r ∈ geo2, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))

/-- **All degrees are between 3 and 9.** -/
theorem degrees (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin 26) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9 := by
  have a (v) : 3 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 11 := ⟨H.reg.degree v, le_eleven geo_ok H.toIsHull s v⟩
  have b := no_pair_of_degree ten (TagData.of_sym ..) c0_nonneg c0_lt_one c0_two (fun r h => holds r (List.mem_append_left _ h)) (lam := 6760710) (mU := 2680971) (m := 2735710) (lo := 3) (hi := 11) (k := 10)
    (by decide +kernel) H s a v
  have c := no_pair_of_degree eleven (TagData.of_sym ..) c0_nonneg c0_lt_one c0_two (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 0) (mU := 0) (m := 0) (lo := 3) (hi := 11)
    (k := 11) (by decide +kernel) H s a v
  have := a v
  omega

/-- a vertex of degree 3 has no neighbour of degree 4 -/
theorem no34 (H : IsHull T c0 Y R g) (s : Sep c0 Y) {C P : Fin 26} (c : (T.nbr C).card = 3) (p : (T.nbr P).card = 4) : ¬ T.edge C P :=
  no34_of c0_lt_one (by norm_num) holds34 (by norm_num) H s c p
/-- the neighbours of a vertex of degree 3 have degrees at least 5 -/
theorem ge5 (H : IsHull T c0 Y R g) (s : Sep c0 Y) {z v : Fin 26} (h3 : (T.nbr z).card = 3) (e : T.edge z v) : 5 ≤ (T.nbr v).card := ge_five (by norm_num) H (no34 H s) h3 e
/-- closed paths of three edges -/
theorem clique3 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (x u y : Fin 26) : T.edge x u → T.edge u y → T.edge y x →
    T.Tri x u y ∨ T.Tri y u x ∨ (∃ w, IsHull.Link3 T x u y w) ∨ ∃ w, IsHull.Link3 T y u x w :=
  clique3_of c0_nonneg c0_lt_one c0_two (by norm_num) geo_ok H s (no34 H s) x u y

/-- the degrees of the neighbours of a vertex of degree 3 that are not excluded -/
def tips : List (ℕ × ℕ × ℕ) := [(5, 5, 6), (5, 5, 7), (5, 5, 8), (5, 5, 9), (5, 6, 6), (5, 6, 7), (5, 6, 8), (5, 6, 9), (5, 7, 7), (5, 7, 8), (5, 8, 8), (6, 6, 6), (6, 6, 7), (6, 6, 8), (6, 6, 9), (6, 7, 7), (6, 7, 8), (6, 8, 8), (7, 7, 7), (7, 7, 8)]
/-- the inequalities with `λ` and the bound for the other vertices -/
def linkL : List (HubL × ℤ × ℤ) := [(link555, 1763595, 698972), (link579, 14697185, 5828125), (link679, 14917657, 5915641)]
/-- **The degrees around a vertex of degree 3** -/
theorem tip (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {z : Fin 26} (h3 : (T.nbr z).card = 3) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr z = {A, B, C} ∧ ((T.nbr A).card, (T.nbr B).card, (T.nbr C).card) ∈ tips := by
  refine links c0_nonneg c0_lt_one c0_two (by norm_num) linkL (lo := 3) (hi := 9) (low := 5) tips (by decide +kernel) ?_ (by decide +kernel) H s (degrees H s) h3 fun v e => ge5 H.toIsHull s h3 e
  simp only [linkL, List.forall_mem_cons]
  exact ⟨fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))), fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))), fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))))), fun _ h => absurd h (by simp)⟩

end L13
#print axioms L13.degrees
#print axioms L13.clique3
#print axioms L13.tip
