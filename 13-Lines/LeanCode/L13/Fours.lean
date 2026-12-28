import Lines.Fours
import Lines.FourRows
import Tammes.DegSlow
import L13.Base
import L13.T16

namespace Matching13
open L13 Tammes Hull27 CertK
set_option maxRecDepth 100000

-- Canonical side permutations. Face case indices [0, 1, 2], chain indices [3, 4, 4, 3].
def rows : List Row := [((8, 0, 0, 0), (8, 0, 0, 0), (8, 0, 0, 0), 1014264),
    ((4, 0, 0, -1), (4, 0, 0, -1), (8, 0, 0, 0), 614203),
    ((0, 0, 0, 0), (4, 0, 0, 1), (4, 0, 0, 1), 588680),
    ((0, 0, 0, 0), (19, 0, 0, 0), (19, 0, 0, 6), 2859889),
    ((19, 0, 0, -6), (24, 3, 0, 0), (43, 0, 0, 0), 3501166)]
theorem checked : ∀ r ∈ rows, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16.cov (by norm_num)) (by decide +kernel)
theorem face_gap : (4622913 : ℝ) / 65536 < 24 * Real.pi := by
  linarith [Real.pi_gt_d6]
theorem chain_gap : (12722110 : ℝ) / 65536 < 62 * Real.pi := by
  linarith [Real.pi_gt_d6]
end Matching13

namespace Second13
open L13 Tammes Hull27 CertK
set_option maxRecDepth 100000

-- Canonical side permutations. five indices [0, 1, 2, 3, 4, 5, 4, 5, 2, 3], six indices [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 2, 3].
def rows : List Row := [((14, 0, 0, -2), (15, 0, 0, 0), (15, 0, 0, 0), 1737178),
    ((7, 0, 0, -2), (7, 0, 0, -2), (14, 0, 0, 2), 1044515),
    ((7, 0, 0, -2), (8, 1, 0, 0), (15, 0, 0, 0), 1258729),
    ((0, 0, 0, 0), (7, 0, 0, 2), (7, 0, 0, 2), 1044342),
    ((6, 0, 0, -2), (8, 1, 0, 0), (14, 0, 0, 0), 1154755),
    ((0, 0, 0, 0), (6, 0, 0, 0), (6, 0, 0, 2), 913072)]
theorem checked : ∀ r ∈ rows, Holds c0 r :=
  DegSlow.any_sound (Tammes.Grid.Cov.grid T16.cov (by norm_num)) (by decide +kernel)
theorem five_gap : (11523489 : ℝ) / 65536 < 56 * Real.pi := by
  linarith [Real.pi_gt_d6]
theorem six_gap : (14775670 : ℝ) / 65536 < 72 * Real.pi := by
  linarith [Real.pi_gt_d6]
end Second13

namespace L13.Fours
open Tammes Hull27 Lines Lines.Fours

private def faceData : Data :=
  bind faceShape Matching13.rows
    [(0, 0), (1, 1), (1, 2), (2, 0), (2, 2), (1, 0), (2, 1)] [4, 4, 4] []

private def faceCert : Certificate c0 faceShape where
  data := faceData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := faceData.rows_of Matching13.checked (by decide +kernel)
  gap := faceData.gap_of (by decide +kernel)

private def chainData : Data :=
  bind chainShape Matching13.rows
    [(4, 2), (3, 5), (4, 4), (3, 1), (4, 2), (3, 5), (4, 4), (3, 1)] [24, 19, 19] [((2, 0), 3, 0), ((4, 0), 3, 0)]

private def chainCert : Certificate c0 chainShape where
  data := chainData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := chainData.rows_of Matching13.checked (by decide +kernel)
  gap := chainData.gap_of (by decide +kernel)

private def fiveData : Data :=
  bind fiveShape Second13.rows
    [(0, 2), (1, 1), (2, 2), (3, 0), (4, 4), (5, 1), (4, 2), (5, 5), (2, 4), (3, 1)] [8, 7, 7, 6] [((3, 0), 1, 0), ((5, 0), 1, 0)]

private def fiveCert : Certificate c0 fiveShape where
  data := fiveData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := fiveData.rows_of Second13.checked (by decide +kernel)
  gap := fiveData.gap_of (by decide +kernel)

private def sixData : Data :=
  bind sixShape Second13.rows
    [(0, 2), (1, 1), (2, 2), (3, 0), (2, 4), (3, 1), (0, 2), (1, 1), (2, 2), (3, 0), (2, 4), (3, 1)] [8, 7, 7, 7, 7] [((3, 0), 1, 0), ((6, 0), 1, 0)]

private def sixCert : Certificate c0 sixShape where
  data := sixData
  balance := by decide +kernel
  fits := by decide +kernel
  rows := sixData.rows_of Second13.checked (by decide +kernel)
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

end L13.Fours
#print axioms L13.Fours.caps
