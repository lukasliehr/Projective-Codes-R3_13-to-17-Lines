import Tammes.GeoCliqueP

/-! # 3-cycles of edges when there are vertices of degree 3

As Tammes/GeoCliqueP.lean, without the hypothesis that all degrees are at least 4: every 3-cycle of edges is a tile or the link of a vertex of degree 3, if no vertex of degree 3 has a
neighbour of degree 4. Take the smallest bad triangle that is not such a link. If there are only two tiles at the corner `u`, with the common side `u y`, then `x y z` is a tile (then `y` has
degree 3 and `x u z` is its link), or it is bad and smaller, hence the link of a vertex `w` of degree 3; then `y` has the neighbours `x, u, z, w` only. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes
open Hull27
variable {N : ℕ}
namespace IsHull
open Turn Hull27.Atlas
variable {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- `x u z` is the link of `w` -/
def Link3 (T : Atlas N) (x u z w : Fin N) : Prop := T.Tri x u w ∧ T.Tri u z w ∧ T.Tri z x w

theorem Link3.rot {x u z w : Fin N} (h : Link3 T x u z w) : Link3 T u z x w := ⟨h.2.1, h.2.2, h.1⟩

theorem nbr_sub (r : T.Regular) {y a : Fin N} (S : Finset (Fin N)) (ha : T.edge y a) (h0 : a ∈ S) (h : ∀ i ∈ S, T.edge y i → T.turn i y ∈ S) : T.nbr y ⊆ S := fun j hj =>
  r.cycle y (· ∈ S) (fun i e hi => h i hi (r.rev e)) a (r.rev ha) h0 j (r.rev (mem_nbr.mp hj))

theorem Link3.card (r : T.Regular) {x u z w : Fin N} (h : Link3 T x u z w) : (T.nbr w).card ≤ 3 := by
  have three : T.nbr w ⊆ {x, u, z} := nbr_sub r _ h.1.yx (by simp) fun i hi _ => by
    simp only [mem_insert, mem_singleton] at hi ⊢
    rcases hi with rfl | rfl | rfl
    · right; right; exact h.2.2.b.next
    · left; exact h.1.b.next
    · right; left; exact h.2.1.b.next
  exact (card_le_card three).trans card_le_three

theorem shrink3 (H : IsHull T c0 Y R g) (S : Sep c0 Y) {a1 l b : ℝ} (B : CliqueTiles c0 a1 l b)
    {e : ℝ} (he : e = 1 ∨ e = -1) (ori : ∀ x u, T.edge x u → 0 < e * det3 (Y x) (Y u) (Y (T.turn x u))) {x u z : Fin N} (h : Bad T Y e x u z)
    (two : T.turn (T.turn x u) u = z) : ∃ y, T.Tri x u y ∧ T.Tri u z y ∧ (T.Tri x y z ∨ Bad T Y e x y z ∧ size Y x y z < size Y x u z) := by
  have r := H.reg
  have s := S.1
  have t1 := r.corner h.xu
  generalize hy : T.turn x u = y at t1 two
  have t2 := r.corner (r.rev t1.uy)
  rw [two] at t2
  have yz : y ≠ z := fun q => h.no (q ▸ t1)
  have xz : x ≠ z := (r.ne h.zx).symm
  have xy : x ≠ y := r.ne (r.rev t1.yx)
  have ux : u ≠ x := (r.ne h.xu).symm
  have uz : u ≠ z := r.ne h.uz
  have at_u : ang (Y u) (Y x) (Y z) = crn T R g u x + crn T R g u y := by
    obtain ⟨m, hm, inj, A, _⟩ := H.chain s he ori h.xu (r.rev h.uz) xz h.d
    have o2 : orb T u x 2 = z := by rw [orb_succ, orb_one, hy, two]
    have : m = 1 := by
      rcases m with _ | _ | m
      · exact absurd (by rw [← hm, ← hy]; rfl) yz
      · rfl
      · have := inj (Set.mem_Iic.mpr (by omega : 2 ≤ m + 1 + 1 + 1)) (Set.mem_Iic.mpr le_rfl) (o2.trans hm.symm)
        omega
    subst this
    rw [A, sum_range_succ, sum_range_one, orb_zero, orb_one, hy]
  obtain ⟨w, hw⟩ := r.pre h.zx
  have at_z := (H.split s he ori t2.b hw ux (Ne.symm xy) h.rot.d).1
  have at_x := (H.split s he ori (r.corner h.zx).a t1.c uz.symm (fun q => h.rot.rot.no (q ▸ r.corner h.zx)) h.rot.rot.d).2.1
  have dn : 0 < e * det3 (Y x) (Y y) (Y z) := by have := at_z.1; rwa [Half.det3_rot] at this
  have at_y := H.other s he ori (r.rev t1.yx) t2.c t1.b xz dn.le
  refine ⟨y, t1, t2.rot, or_iff_not_imp_left.mpr fun no => ⟨⟨r.rev t1.yx, r.rev t2.yx, h.zx, no, dn.le⟩, ?_⟩⟩
  have e1 := H.crn_ex S B t1
  have e2 := H.crn_ex S B t2
  unfold size
  rw [at_u, at_z.2, at_x.2]
  linarith

/-- **Every 3-cycle of edges is a tile or the link of a vertex of degree 3**, if the neighbours of such a vertex do not have the degree 4. -/
theorem clique3 (H : IsHull T c0 Y R g) (S : Sep c0 Y) (deg : ∀ y w, T.edge y w → (T.nbr w).card ≤ 3 → 5 ≤ (T.nbr y).card) {a1 l b : ℝ} (B : CliqueTiles c0 a1 l b)
    (n : CliqueNumP c0 a1) (x u y : Fin N) (h1 : T.edge x u) (h2 : T.edge u y) (h3 : T.edge y x) : T.Tri x u y ∨ T.Tri y u x ∨ (∃ w, Link3 T x u y w) ∨ ∃ w, Link3 T y u x w := by
  obtain ⟨e, he, ori⟩ := H.ori
  have r := H.reg
  have s := S.1
  -- no bad triangle
  have key : ∀ x u z, ¬ (Bad T Y e x u z ∧ ¬ ∃ w, Link3 T x u z w) := by
    by_contra q
    push Not at q
    obtain ⟨x0, u0, z0, h0⟩ := q
    obtain ⟨⟨x, u, z⟩, hp, least⟩ := (univ.filter fun p : Fin N × Fin N × Fin N => Bad T Y e p.1 p.2.1 p.2.2 ∧ ¬ ∃ w, Link3 T p.1 p.2.1 p.2.2 w).exists_min_image
      (fun p => size Y p.1 p.2.1 p.2.2) ⟨(x0, u0, z0), by simpa using h0⟩
    simp only [mem_filter, mem_univ, true_and, Prod.forall] at hp least
    -- the three corners
    have at_corner {x u z : Fin N} (h : Bad T Y e x u z) (nl : ¬ ∃ w, Link3 T x u z w)
        (sz : ∀ a b c, Bad T Y e a b c → (¬ ∃ w, Link3 T a b c w) → size Y x u z ≤ size Y a b c) :
        a1 + (l * ((c0 - ⟪Y u, Y x⟫) / (1 - c0)) - b) + (l * ((c0 - ⟪Y u, Y z⟫) / (1 - c0)) - b) ≤ ang (Y u) (Y x) (Y z) ∧
        3 * a1 ≤ ang (Y u) (Y x) (Y z) ∧ ang (Y u) (Y x) (Y z) ≤ Real.pi ∧
        ⟪Y x, Y z⟫ - ⟪Y u, Y x⟫ * ⟪Y u, Y z⟫ = √((1 - ⟪Y u, Y x⟫ ^ 2) * (1 - ⟪Y u, Y z⟫ ^ 2)) * Real.cos (ang (Y u) (Y x) (Y z)) := by
      obtain ⟨w, hw⟩ := r.pre h.uz
      have xz : x ≠ z := (r.ne h.zx).symm
      have yz : T.turn x u ≠ z := fun q => h.no (q ▸ r.corner h.xu)
      have sp := (H.split s he ori ⟨h.xu, rfl⟩ hw xz yz h.d).2.2
      have ch := H.chain s he ori h.xu (r.rev h.uz) xz h.d
      rcases sp with ⟨two, _⟩ | ⟨v, hv, le⟩
      · obtain ⟨y, t1, t2, t3 | ⟨hy, lt⟩⟩ := shrink3 H S B he ori h two
        · exact absurd ⟨y, t1, t2, t3.rot.rot⟩ nl
        by_cases k : ∃ w, Link3 T x y z w
        · obtain ⟨w, l1, l2, l3⟩ := k
          have four : T.nbr y ⊆ {x, u, z, w} := nbr_sub r _ t1.yx (by simp) fun i hi _ => by
            simp only [mem_insert, mem_singleton] at hi ⊢
            rcases hi with rfl | rfl | rfl | rfl
            · right; right; right; exact l1.a.next
            · left; exact t1.b.next
            · right; left; exact t2.b.next
            · right; right; left; exact l2.c.next
          have c4 : (T.nbr y).card ≤ 4 := (card_le_card four).trans card_le_four
          have := deg y w (r.rev l2.yx) (Link3.card r ⟨l1, l2, l3⟩)
          omega
        · exact absurd (sz _ _ _ hy k) (not_le.mpr lt)
      · have f1 := H.crn_first S B h.xu
        have f2 := H.crn_last S B hw
        have g1 := H.crn_lo S B h.xu
        have g2 := H.crn_lo S B hv
        have g3 := H.crn_lo S B hw.edge
        obtain ⟨m, hm, _, A, le'⟩ := ch
        have D := H.orb_dir s he ori h.xu (m + 1)
        rw [hm, ← A] at D
        refine ⟨by linarith, by linarith, le', ?_⟩
        have := D.c
        rw [rr, rr, ← Real.sqrt_mul (cs_nonneg (s u) (s x)), cs_self (s x), cs_self (s z)] at this
        exact this
    have c1 := at_corner hp.1 hp.2 fun a b c h1 h2 => least a b c ⟨h1, h2⟩
    have c2 := at_corner hp.1.rot (fun ⟨w, h⟩ => hp.2 ⟨w, h.rot.rot⟩) fun a b c h1 h2 => by rw [size_rot]; exact least a b c ⟨h1, h2⟩
    have hp := hp.1
    have lo {a b : Fin N} (h : T.edge a b) : 0 < ⟪Y a, Y b⟫ := by linarith [H.prod_lo n.c00 h, n.lo]
    have hi {a b : Fin N} (h : T.edge a b) : ⟪Y a, Y b⟫ < 1 := (S.2 _ _ (r.ne h)).trans_lt n.c01
    -- an angle above `π / 2`: the opposite product is at most the product of the other two
    have big {A q p : ℝ} (h3 : 3 * a1 ≤ A) (hA : A ≤ Real.pi) (e : p = √q * Real.cos A) : p ≤ 0 := by
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [n.a, Real.pi_lt_d4]) (by linarith [Real.pi_pos]))
    have e1 := big c1.2.1 c1.2.2.1 c1.2.2.2
    have e2 := big c2.2.1 c2.2.2.1 c2.2.2.2
    rw [real_inner_comm (Y u) (Y z), real_inner_comm (Y x) (Y z)] at e2
    have p0 := lo (r.rev hp.xu)
    have q1 := hi hp.uz
    have w0 := lo (r.rev hp.zx)
    have w1 := hi (r.rev hp.zx)
    have q0 := lo hp.uz
    -- `W ≤ P Q < P` and `P ≤ Q W < W`
    nlinarith [mul_lt_mul_of_pos_left q1 p0, mul_lt_mul_of_pos_left q1 w0]
  by_cases t : T.Tri x u y
  · exact Or.inl t
  by_cases t' : T.Tri y u x
  · exact Or.inr (Or.inl t')
  refine Or.inr (Or.inr ?_)
  rcases le_total 0 (e * det3 (Y x) (Y u) (Y y)) with d | d
  · left; by_contra q
    exact key x u y ⟨⟨h1, h2, h3, t, d⟩, q⟩
  · right; by_contra q
    exact key y u x ⟨⟨r.rev h2, r.rev h1, r.rev h3, t', by
      have : det3 (Y y) (Y u) (Y x) = -det3 (Y x) (Y u) (Y y) := by unfold det3; ring
      rw [this]; linarith⟩, q⟩

end IsHull
end Tammes
#print axioms Tammes.IsHull.clique3
