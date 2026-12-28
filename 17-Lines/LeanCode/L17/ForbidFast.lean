import L17.ForbidFK
import L17.Forbid
import Lines.ForbidL
import Lines.SrchForbid

/-! # Small forbidden maps for 17 lines: the fast test

`partF`: a list of fast rows excludes its small maps for every class of a family. -/

noncomputable section
namespace L17.Fb
open Lines Lines.Forbid Tammes Hull27

theorem bk_eq : L17.LBc16x16.L = [bk] := by rfl
theorem caseN : Case (8167897 / 10000000) 34 [bk] pr ((36103 : ℕ) : ℤ) ((144894 : ℕ) : ℤ) := bk_eq ▸ case

theorem partF {τ : Equiv.Perm (Fin 34)} {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA τ T (8167897 / 10000000) Y R g) (s : Sep (8167897 / 10000000) Y) {I k : ℕ} {ds : List Dg} {tr : Tr} (F : famOK I k ds = true) (ht : Trs tr ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b E m PT a : ℕ} {Ws : List ℕ} (co : comsF tr b E m = true) (ok : rowsF I ds b E m PT a Ws = true) : Part T τ PT a (a + Ws.length) :=
  rowsF_sound caseN (by decide) F ht H s hj C co ok
/-- a block of rows excludes its small maps -/
theorem blkF_ok {τ : Equiv.Perm (Fin 34)} {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA τ T (8167897 / 10000000) Y R g) (s : Sep (8167897 / 10000000) Y) {I k : ℕ} {ds : List Dg} {tr : Tr} (F : famOK I k ds = true) (ht : Trs tr ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b : ℕ} {B : List ℕ} (ok : blkF tr I ds b B = true) : Part T τ (blkPT B) 0 (B.length - 3) :=
  blkF_sound caseN (by decide) F ht H s hj C ok
end L17.Fb
end
#print axioms L17.Fb.partF
#print axioms L17.Fb.blkF_ok
