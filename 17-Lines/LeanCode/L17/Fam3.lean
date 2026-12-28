import L17.Fam3K
import L17.ForbidFast

/-! # The family `Fam3` of 118 classes for 17 lines

`In T`: the numbers of the degrees of `T` are one of the 118 classes. `part`: fast rows exclude their small maps in every such map. -/

noncomputable section
namespace L17.Fam3
open Lines Lines.Forbid Tammes Hull27
theorem trs : Trs tr ds := ⟨TL, trs_ok, fun _ => rfl⟩
/-- `T` belongs to a class of the family -/
def In (T : Atlas 34) : Prop := ∃ q ∈ qs, Price.IsClass T 7 dg q
theorem In.cls {T : Atlas 34} (h : In T) : ∃ j < k, Cls T (dsF ds j) := by
  obtain ⟨q, hq, C⟩ := h
  have C := Cls.ofClass C dgOK
  have m : dsOf 7 dg q ∈ (List.range k).map (dsF ds) := by rw [same]; exact List.mem_map_of_mem hq
  obtain ⟨j, hj, e⟩ := List.mem_map.mp m
  exact ⟨j, List.mem_range.mp hj, e ▸ C⟩
theorem part {τ : Equiv.Perm (Fin 34)} {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA τ T (8167897 / 10000000) Y R g) (s : Sep (8167897 / 10000000) Y) (F : In T) {b E m PT a : ℕ} {Ws : List ℕ}
    (co : Fb.comsF tr b E m = true) (ok : Fb.rowsF I ds b E m PT a Ws = true) : Part T τ PT a (a + Ws.length) := by
  obtain ⟨j, hj, C⟩ := F.cls
  exact Fb.partF H s L17.Fam3.ok trs hj C co ok
/-- a block of rows with `m` small maps -/
theorem blk {τ : Equiv.Perm (Fin 34)} {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA τ T (8167897 / 10000000) Y R g) (s : Sep (8167897 / 10000000) Y) (F : In T) {b m : ℕ} {B : List ℕ}
    (ok : Fb.blkF tr I ds b B = true) (hm : B.length = m + 3) : Part T τ (blkPT B) 0 m := by
  obtain ⟨j, hj, C⟩ := F.cls
  have := Fb.blkF_ok H s L17.Fam3.ok trs hj C ok
  rwa [hm, Nat.add_sub_cancel] at this
end L17.Fam3
end
#print axioms L17.Fam3.part
#print axioms L17.Fam3.blk
