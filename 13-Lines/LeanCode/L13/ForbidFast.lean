import L13.ForbidFK
import L13.Forbid
import Lines.ForbidL
import Lines.SrchForbid

/-! # Small forbidden maps for 13 lines: the fast test

`partF`: a list of fast rows excludes its small maps for every class of a family. -/

noncomputable section
namespace L13.Fb
open Lines Lines.Forbid Tammes Hull27

theorem bk_eq : L13.LB16x16.L = [bk] := by rfl
theorem caseN : Case (7681374 / 10000000) 26 [bk] pr ((36624 : ℕ) : ℤ) ((147134 : ℕ) : ℤ) := bk_eq ▸ case

theorem partF {τ : Equiv.Perm (Fin 26)} {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ} (H : IsHullA τ T (7681374 / 10000000) Y R g) (s : Sep (7681374 / 10000000) Y) {I k : ℕ} {ds : List Dg} {tr : Tr} (F : famOK I k ds = true) (ht : Trs tr ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b E m PT a : ℕ} {Ws : List ℕ} (co : comsF tr b E m = true) (ok : rowsF I ds b E m PT a Ws = true) : Part T τ PT a (a + Ws.length) :=
  rowsF_sound caseN (by decide) F ht H s hj C co ok
end L13.Fb
end
#print axioms L13.Fb.partF
