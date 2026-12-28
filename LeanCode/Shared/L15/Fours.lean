import Lines.Fours
import Lines.FourRows
import Tammes.DegSlow
import Shared.L15.Base
import Shared.L15.T16

/-! # 15 lines: neighbours with four neighbours

`Fours.neighbours`: a vertex with four, five or six neighbours has at most one, two or three neighbours with four neighbours. The inequalities for the triangles around such a vertex are in `rows`. -/

namespace Matching15
open L15 Tammes Hull27 CertK
set_option maxRecDepth 100000

-- Each row is an inequality for one triangle: the coefficients of its three sides, and a bound.
def rows : List Row := [((8, 0, 0, 0), (8, 0, 0, 0), (8, 0, 0, 0), 996384),
    ((4, 0, 0, -1), (4, 0, 0, -1), (8, 0, 0, 0), 609108),
    ((0, 0, 0, 0), (4, 0, 0, 1), (4, 0, 0, 1), 585246),
    ((0, 0, 0, 0), (13, 0, 0, 0), (13, 0, 0, 4), 1938497),
    ((13, 0, 0, -4), (16, 2, 0, 0), (29, 0, 0, 0), 2362236)]
theorem checked : ∀ r ∈ rows, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16.cov (by norm_num)) (by decide +kernel)
theorem face_gap : (4579446 : ℝ) / 65536 < 24 * Real.pi := by
  linarith [Real.pi_gt_d6]
theorem chain_gap : (8601466 : ℝ) / 65536 < 42 * Real.pi := by
  linarith [Real.pi_gt_d6]
end Matching15

namespace Second15
open L15 Tammes Hull27 CertK
set_option maxRecDepth 100000

-- Rows as above, for the neighbourhoods of a vertex with five and with six neighbours.
def rows : List Row := [((14, 0, 0, -1), (15, 0, 0, 0), (15, 0, 0, 0), 1732844),
    ((7, 0, 0, -2), (7, 0, 0, -2), (14, 0, 0, 1), 1035344),
    ((7, 0, 0, -2), (8, 1, 0, 0), (15, 0, 0, 0), 1250626),
    ((0, 0, 0, 0), (7, 0, 0, 2), (7, 0, 0, 2), 1038814),
    ((6, 0, 0, -2), (8, 1, 0, 0), (14, 0, 0, 0), 1145021),
    ((0, 0, 0, 0), (6, 0, 0, 0), (6, 0, 0, 2), 909432),
    ((8, 0, 0, -1), (8, 0, 0, 0), (8, 0, 0, 0), 952040),
    ((4, 0, 0, -1), (4, 0, 0, -1), (8, 0, 0, 1), 609183),
    ((4, 0, 0, -1), (4, 1, 0, 0), (8, 0, 0, 0), 673520),
    ((0, 0, 0, 0), (4, 0, 0, 1), (4, 0, 0, 1), 585246)]
theorem checked : ∀ r ∈ rows, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16.cov (by norm_num)) (by decide +kernel)
theorem five_gap : (11455974 : ℝ) / 65536 < 56 * Real.pi := by
  linarith [Real.pi_gt_d6]
theorem six_gap : (8157510 : ℝ) / 65536 < 40 * Real.pi := by
  linarith [Real.pi_gt_d6]
end Second15

namespace L15.Fours
open Tammes Hull27 Lines Lines.Fours

private def faceData : Data :=
  bind faceShape Matching15.rows
    [(0, 0), (1, 1), (1, 2), (2, 0), (2, 2), (1, 0), (2, 1)] [4, 4, 4] []

private def faceCert : Certificate c0 faceShape where
  data := faceData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := faceData.rows_of Matching15.checked (by decide +kernel)
  gap := faceData.gap_of (by decide +kernel)

private def chainData : Data :=
  bind chainShape Matching15.rows
    [(4, 2), (3, 5), (4, 4), (3, 1), (4, 2), (3, 5), (4, 4), (3, 1)] [16, 13, 13] [((2, 0), 2, 0), ((4, 0), 2, 0)]

private def chainCert : Certificate c0 chainShape where
  data := chainData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := chainData.rows_of Matching15.checked (by decide +kernel)
  gap := chainData.gap_of (by decide +kernel)

private def fiveData : Data :=
  bind fiveShape Second15.rows
    [(0, 2), (1, 1), (2, 2), (3, 0), (4, 4), (5, 1), (4, 2), (5, 5), (2, 4), (3, 1)] [8, 7, 7, 6] [((3, 0), 1, 0), ((5, 0), 1, 0)]

private def fiveCert : Certificate c0 fiveShape where
  data := fiveData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := fiveData.rows_of Second15.checked (by decide +kernel)
  gap := fiveData.gap_of (by decide +kernel)

private def sixData : Data :=
  bind sixShape Second15.rows
    [(6, 2), (7, 1), (8, 2), (9, 0), (8, 4), (9, 1), (6, 2), (7, 1), (8, 2), (9, 0), (8, 4), (9, 1)] [4, 4, 4, 4, 4] [((3, 0), 1, 0), ((6, 0), 1, 0)]

private def sixCert : Certificate c0 sixShape where
  data := sixData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := sixData.rows_of Second15.checked (by decide +kernel)
  gap := sixData.gap_of (by decide +kernel)

def cert : Certificates c0 := ⟨faceCert,chainCert,fiveCert,sixCert⟩

theorem caps {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) :
    (∀ v u, T.edge v u → ∀ d ∈ [4,5,6], (T.nbr v).card = d → (T.word v u).count 4 ≤ d-3) ∧
    (∀ v, ∀ d ∈ [4,5,6], (T.nbr v).card = d →
      ((T.nbr v).filter (fun x => (T.nbr x).card = 4)).card ≤ d-3) :=
  cert.caps c0_lt_one H s

theorem neighbours {N : Nat} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → V}
    {R g : Fin N → Fin N → ℝ} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (v : Fin N) :
    ((T.nbr v).filter (fun u => (T.nbr u).card = 4)).card ≤ Lines.Fours.cap (T.nbr v).card :=
  cert.neighbours c0_lt_one H s v

end L15.Fours
#print axioms L15.Fours.caps
