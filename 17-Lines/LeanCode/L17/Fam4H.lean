import L17.Fam4G
import L17.Fam4HK
import L17.ForbidH

/-! # The family `Fam4` for the cheaper test, different slopes -/

set_option maxRecDepth 100000
noncomputable section
namespace L17.Fam4
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
/-- a block of rows with `m` small maps -/
theorem blkH {τ : Equiv.Perm (Fin 34)} {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA τ T (8167897 / 10000000) Y R g) (s : Sep (8167897 / 10000000) Y) (F : In T) {m : ℕ} {B : List ℕ} (ok : tH B = true) (hm : B.length = m + 3) : Part T τ (blkPT B) 0 m := by
  obtain ⟨j, hj, C⟩ := F.cls
  have := Gb.blkH_ok H s vrs L17.Fam4.ok tqs hj C ok
  rwa [hm, Nat.add_sub_cancel] at this
end L17.Fam4
end
#print axioms L17.Fam4.blkH
