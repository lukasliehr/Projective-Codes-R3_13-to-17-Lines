import L13.Fam5
import L13.Fam5GK
import L13.ForbidG

/-! # The family `Fam5` for the cheaper test -/

set_option maxRecDepth 100000
noncomputable section
namespace L13.Fam5
open Lines Lines.Forbid Lines.Forbid.G Tammes Hull27
theorem tqs : Tqs tq ds := ⟨TL, trs_ok, fun _ _ _ => rfl⟩
theorem vrs : Vrs mnF 5 ds := ⟨fun _ => rfl, by decide +kernel⟩
/-- a block of rows with `m` small maps -/
theorem blkG {τ : Equiv.Perm (Fin 26)} {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ} (H : IsHullA τ T (7681374 / 10000000) Y R g) (s : Sep (7681374 / 10000000) Y) (F : In T) {m : ℕ} {B : List ℕ} (ok : tG B = true) (hm : B.length = m + 3) : Part T τ (blkPT B) 0 m := by
  obtain ⟨j, hj, C⟩ := F.cls
  have := Gb.blkG_ok H s vrs L13.Fam5.ok tqs hj C ok
  rwa [hm, Nat.add_sub_cancel] at this
end L13.Fam5
end
#print axioms L13.Fam5.blkG
