import Lines.ForbidH4
import L17.ForbidHK
import L17.ForbidG

/-! # Small forbidden maps for 17 lines: the cheaper test, different slopes -/

noncomputable section
namespace L17.Gb
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
/-- a block of rows excludes its small maps -/
theorem blkH_ok {τ : Equiv.Perm (Fin 34)} {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA τ T (8167897 / 10000000) Y R g) (s : Sep (8167897 / 10000000) Y) {I k : ℕ} {ds : List Dg} {tq : Tq} {mnF : Vr} {bs : ℕ} (VV : Vrs mnF bs ds) (F : famOK I k ds = true) (ht : Tqs tq ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b : ℕ} {B : List ℕ} (ok : Gb.blkH tq mnF bs I ds b B = true) : Part T τ (blkPT B) 0 (B.length - 3) :=
  Pe.blkH_sound (tpOK_ok tp) Fb.caseN (by decide) (by norm_num) VV F ht H s hj C ok
end L17.Gb
end
#print axioms L17.Gb.blkH_ok
