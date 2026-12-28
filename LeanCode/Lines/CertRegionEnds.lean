import Lines.CertRegionAbs

/-! # A tree whose exits lie in regions around the best configuration or in empty cells

`ends_region` of `Lines/CertRegion.lean` with a second list of regions: cells that contain no configuration (`NoneIn`, `Lines/CertRegionAbs.lean`). -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Lines Lines.LocK
open scoped RealInnerProductSpace

variable {n N F G : ℕ} [NeZero N] {EL : List (ℕ × ℕ)} {c0 : ℝ} (h : N = n + n)

/-- `Bs`: regions given relative to the table `tp` of the best configuration `X`; `Cs`: empty cells, given by bounds of the inner products themselves -/
theorem ends_cells (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (t : Into h c0 F EL (rootQ EL.length) Ls) {D : List (ℕ × ℕ)} (ne : D ≠ [])
    (iso : (D.all fun d => isoQ n F G d.1 d.2) = true) {Bs Cs : List (List (Rg N))} {q : ℕ} {cn cd : ℤ} {tp : Fin N → Fin N → ℤ}
    (e : (Ls.all fun Z => D.any fun d => (Bs.any fun B => regQ n EL B q cn cd tp d.2 Z) || Cs.any fun B => regQ n EL B q cn cd (fun _ _ => 0) d.2 Z) = true)
    (hc : c0 = (cn : ℝ) / cd) {c : ℝ} (c1 : -1 ≤ c) (cc : c ≤ c0) {X : Fin n → V}
    (u : ∀ B ∈ Bs, ∀ Z : Fin n → V, SepL c Z → NearR B q (full h (triQ N n G)) (fun i j => (tp i j : ℝ) / 10 ^ 24) (lift h Z) → CongruentL Z X)
    (u0 : ∀ B ∈ Cs, NoneIn h c q (full h (triQ N n G)) B) :
    SEndL h c0 c (full h (triQ N n G)) fun Y => CongruentL Y X := fun Y T R g s sep S Sh => by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨Z, hZ, s', C⟩ := Into.exits h h0 h1 m t (List.all_eq_true.mp iso d hd) (sep.mono cc) S Sh
  obtain ⟨d', hd', e'⟩ := List.any_eq_true.mp (List.all_eq_true.mp e Z hZ)
  rcases Bool.or_eq_true _ _ |>.mp e' with e' | e'
  · obtain ⟨B, hB, e'⟩ := List.any_eq_true.mp e'
    obtain ⟨ρ, r, near⟩ := C.near_region h (List.all_eq_true.mp iso d' hd') hc e'
    rw [r.lift] at near
    exact (r.congruent Y).symm.trans (u B hB _ (sep.pull c1 r) near)
  · obtain ⟨B, hB, e'⟩ := List.any_eq_true.mp e'
    obtain ⟨ρ, r, near⟩ := C.near_region h (List.all_eq_true.mp iso d' hd') hc e'
    rw [r.lift] at near
    exact (u0 B hB _ (sep.pull c1 r) near).elim
end Lines.Pair
#print axioms Lines.Pair.ends_cells
