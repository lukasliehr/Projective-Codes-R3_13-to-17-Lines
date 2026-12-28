import Lines.ForbidG9
import L13.ForbidGK
import L13.ForbidFast

/-! # Small forbidden maps for 13 lines: the cheaper test -/

noncomputable section
namespace L13.Gb
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
/-- a block of rows excludes its small maps -/
theorem blkG_ok {τ : Equiv.Perm (Fin 26)} {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ} (H : IsHullA τ T (7681374 / 10000000) Y R g) (s : Sep (7681374 / 10000000) Y) {I k : ℕ} {ds : List Dg} {tq : Tq} {mnF : Vr} {bs : ℕ} (VV : Vrs mnF bs ds) (F : famOK I k ds = true) (ht : Tqs tq ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b : ℕ} {B : List ℕ} (ok : Gb.blkG tq mnF bs I ds b B = true) : Part T τ (blkPT B) 0 (B.length - 3) :=
  blkG_sound (tpOK_ok tp) Fb.caseN (by decide) (by norm_num) VV F ht H s hj C ok
end L13.Gb
end
#print axioms L13.Gb.blkG_ok
