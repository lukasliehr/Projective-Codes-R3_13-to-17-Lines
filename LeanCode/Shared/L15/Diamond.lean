import Lines.Diamond
import Lines.FourRows
import Shared.L15.Fours

/-! # 15 lines: two adjacent triangles

`Diamond.sum19`: the four corners of two triangles with a common edge have together at least 19 neighbours. -/

namespace L15.Diamond
open Tammes Hull27 CertK Lines Lines.Fours
set_option maxRecDepth 100000

private def fresh : List Row := [((25, 0, 0, -3), (28, 0, 0, 0), (29, 0, 0, -1), 3029561),
  ((12, 0, 0, -4), (13, 0, 0, -3), (25, 0, 0, 3), 1864622),
  ((23, 0, 0, -4), (27, 0, 0, -1), (28, 0, 0, 0), 2850030),
  ((11, 0, 0, -4), (12, 0, 0, -3), (23, 0, 0, 4), 1762269),
  ((0, 0, 0, 0), (12, 0, 0, 3), (12, 0, 0, 4), 1819089),
  ((11, 0, 0, -4), (16, 2, 0, 1), (27, 0, 0, 1), 2293374),
  ((0, 0, 0, 0), (11, 0, 0, 0), (11, 0, 0, 4), 1701985),
  ((13, 0, 0, -4), (16, 2, 0, -1), (29, 0, 0, 1), 2327190),
  ((0, 0, 0, 0), (13, 0, 0, 3), (13, 0, 0, 4), 1938722),
  ((56, 0, 0, -4), (56, 0, 0, -4), (64, 0, 0, 0), 6444256),
  ((24, 0, 0, -8), (32, 0, 1, 0), (56, 0, 0, 4), 4643239),
  ((0, 0, 0, 0), (24, 0, 0, 0), (24, 0, 0, 8), 3637728),
  ((8, 0, 0, -1), (8, 0, 0, -1), (8, 0, 0, 0), 886664)]
private def rows : List Row := Matching15.rows ++ Second15.rows ++ fresh
private theorem fresh_ok : ∀ r ∈ fresh, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16.cov (by norm_num)) (by decide +kernel)
private theorem checked : ∀ r ∈ rows, Holds c0 r := by
  intro r h; simp only [rows,List.mem_append] at h
  rcases h with (h | h) | h
  exacts [Matching15.checked r h,Second15.checked r h,fresh_ok r h]

private def D4550 : Data := bind shape4550 rows
  [(15, 2), (16, 5), (17, 2), (18, 5), (19, 2), (20, 2), (21, 5), (21, 2), (22, 4), (23, 1)] [16, 13, 12, 11] [((4, 0), 2, 0)]
private def C4550 : Certificate c0 shape4550 :=
  ⟨D4550,by decide +kernel,by decide +kernel,D4550.rows_of checked (by decide +kernel),
   D4550.gap_of (by decide +kernel)⟩

private def D5540 : Data := bind shape5540 rows
  [(17, 4), (18, 1), (21, 4), (15, 4), (16, 1), (19, 4), (22, 2), (23, 5), (20, 4), (21, 1)] [16, 11, 12, 13] [((4, 0), 2, 0)]
private def C5540 : Certificate c0 shape5540 :=
  ⟨D5540,by decide +kernel,by decide +kernel,D5540.rows_of checked (by decide +kernel),
   D5540.gap_of (by decide +kernel)⟩

private def D5450 : Data := bind shape5450 rows
  [(24, 0), (25, 1), (26, 4), (24, 2), (25, 5), (25, 2), (26, 5), (26, 2), (25, 4), (26, 1)] [32, 24, 32, 24] [((5, 2), 0, 1), ((4, 0), 0, 1)]
private def C5450 : Certificate c0 shape5450 :=
  ⟨D5450,by decide +kernel,by decide +kernel,D5450.rows_of checked (by decide +kernel),
   D5450.gap_of (by decide +kernel)⟩

private def D45400 : Data := bind shape45400 rows
  [(27, 0), (12, 1), (27, 2), (12, 1), (2, 2), (12, 2), (2, 0), (2, 2), (12, 0), (2, 1)] [4, 4, 4, 4] []
private def C45400 : Certificate c0 shape45400 :=
  ⟨D45400,by decide +kernel,by decide +kernel,D45400.rows_of checked (by decide +kernel),
   D45400.gap_of (by decide +kernel)⟩

def cert : Diamonds c0 := ⟨C4550,C5540,C5450,C45400⟩

theorem sum19 {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v a b c : Fin N}
    (t : T.Tri v a b) (u : T.Tri v b c) (hv : 4 ≤ (T.nbr v).card) (ha : 4 ≤ (T.nbr a).card)
    (hb : 4 ≤ (T.nbr b).card) (hc : 4 ≤ (T.nbr c).card) :
    19 ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card :=
  cert.sum19 L15.Fours.cert c0_lt_one H s t u hv ha hb hc

theorem edge19 {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v b : Fin N}
    (e : T.edge v b) (dv : 4 ≤ (T.nbr v).card) (db : 4 ≤ (T.nbr b).card)
    (dl : 4 ≤ (T.nbr (T.turn v b)).card) (dr : 4 ≤ (T.nbr (T.turn b v)).card) :
    19 ≤ (T.nbr v).card + (T.nbr b).card + (T.nbr (T.turn v b)).card + (T.nbr (T.turn b v)).card := by
  have h := sum19 H s (H.reg.corner (H.reg.rev e)).rot (H.reg.corner e) dv dr db dl
  omega

end L15.Diamond
#print axioms L15.Diamond.edge19
