import Lines.Diamond
import Lines.FourRows
import L13.Fours

namespace L13.Diamond
open Tammes Hull27 CertK Lines Lines.Fours
set_option maxRecDepth 100000

private def fresh : List Row := [((25, 0, 0, -3), (28, 0, 0, 0), (29, 0, 0, -1), 3087117),
  ((12, 0, 0, -4), (13, 0, 0, -3), (25, 0, 0, 3), 1880111),
  ((23, 0, 0, -3), (27, 0, 0, -1), (28, 0, 0, 0), 2889405),
  ((11, 0, 0, -4), (12, 0, 0, -3), (23, 0, 0, 3), 1702346),
  ((0, 0, 0, 0), (12, 0, 0, 3), (12, 0, 0, 4), 1826360),
  ((11, 0, 0, -4), (16, 2, 0, 0), (27, 0, 0, 1), 2272681),
  ((0, 0, 0, 0), (11, 0, 0, 0), (11, 0, 0, 4), 1708088),
  ((13, 0, 0, -4), (16, 2, 0, 0), (29, 0, 0, 1), 2389392),
  ((0, 0, 0, 0), (13, 0, 0, 3), (13, 0, 0, 4), 1948285),
  ((110, 0, 0, -9), (110, 0, 0, -9), (128, 0, 0, 0), 12797977),
  ((46, 0, 0, -15), (64, 0, 1, 0), (110, 0, 0, 9), 9280974),
  ((0, 0, 0, 0), (46, 0, 0, 0), (46, 0, 0, 15), 6966096),
  ((96, 0, 0, -9), (96, 0, 0, -8), (96, 0, 0, 0), 10713834),
  ((48, 0, 1, -12), (48, 0, 1, -12), (96, 0, 0, 8), 7266123),
  ((48, 0, 1, -12), (48, 0, 1, -12), (96, 0, 0, 9), 7266162),
  ((0, 0, 0, 0), (48, 0, 1, 12), (48, 0, 1, 12), 7066428)]
private def rows : List Row := Matching13.rows ++ Second13.rows ++ fresh
private theorem fresh_ok : ∀ r ∈ fresh, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16.cov (by norm_num)) (by decide +kernel)
private theorem checked : ∀ r ∈ rows, Holds c0 r := by
  intro r h; simp only [rows,List.mem_append] at h
  rcases h with (h | h) | h
  exacts [Matching13.checked r h,Second13.checked r h,fresh_ok r h]

private def D4550 : Data := bind shape4550 rows
  [(11, 2), (12, 5), (13, 2), (14, 5), (15, 2), (16, 2), (17, 5), (17, 2), (18, 4), (19, 1)] [16, 13, 12, 11] [((4, 0), 2, 0)]
private def C4550 : Certificate c0 shape4550 :=
  ⟨D4550,by decide +kernel,by decide +kernel,D4550.rows_of checked (by decide +kernel),
   D4550.gap_of (by decide +kernel)⟩

private def D5540 : Data := bind shape5540 rows
  [(13, 4), (14, 1), (17, 4), (11, 4), (12, 1), (15, 4), (18, 2), (19, 5), (16, 4), (17, 1)] [16, 11, 12, 13] [((4, 0), 2, 0)]
private def C5540 : Certificate c0 shape5540 :=
  ⟨D5540,by decide +kernel,by decide +kernel,D5540.rows_of checked (by decide +kernel),
   D5540.gap_of (by decide +kernel)⟩

private def D5450 : Data := bind shape5450 rows
  [(20, 0), (21, 1), (22, 4), (20, 2), (21, 5), (21, 2), (22, 5), (22, 2), (21, 4), (22, 1)] [64, 46, 64, 46] [((5, 2), 0, 1), ((4, 0), 0, 1)]
private def C5450 : Certificate c0 shape5450 :=
  ⟨D5450,by decide +kernel,by decide +kernel,D5450.rows_of checked (by decide +kernel),
   D5450.gap_of (by decide +kernel)⟩

private def D45400 : Data := bind shape45400 rows
  [(23, 0), (24, 1), (23, 2), (25, 1), (26, 2), (24, 2), (26, 0), (26, 2), (25, 0), (26, 1)] [48, 48, 48, 48] [((10, 2), 0, 1), ((1, 10), 0, 1), ((7, 3), 0, 1), ((2, 7), 0, 1), ((3, 4), 0, 1), ((4, 0), 0, 1), ((5, 0), 0, 1), ((5, 1), 0, 1)]
private def C45400 : Certificate c0 shape45400 :=
  ⟨D45400,by decide +kernel,by decide +kernel,D45400.rows_of checked (by decide +kernel),
   D45400.gap_of (by decide +kernel)⟩

def cert : Diamonds c0 := ⟨C4550,C5540,C5450,C45400⟩

theorem sum19 {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v a b c : Fin N}
    (t : T.Tri v a b) (u : T.Tri v b c) (hv : 4 ≤ (T.nbr v).card) (ha : 4 ≤ (T.nbr a).card)
    (hb : 4 ≤ (T.nbr b).card) (hc : 4 ≤ (T.nbr c).card) :
    19 ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card :=
  cert.sum19 L13.Fours.cert c0_lt_one H s t u hv ha hb hc

theorem edge19 {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {v b : Fin N}
    (e : T.edge v b) (dv : 4 ≤ (T.nbr v).card) (db : 4 ≤ (T.nbr b).card)
    (dl : 4 ≤ (T.nbr (T.turn v b)).card) (dr : 4 ≤ (T.nbr (T.turn b v)).card) :
    19 ≤ (T.nbr v).card + (T.nbr b).card + (T.nbr (T.turn v b)).card + (T.nbr (T.turn b v)).card := by
  have h := sum19 H s (H.reg.corner (H.reg.rev e)).rot (H.reg.corner e) dv dr db dl
  omega

end L13.Diamond
#print axioms L13.Diamond.edge19
