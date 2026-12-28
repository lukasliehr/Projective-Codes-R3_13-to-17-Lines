import Lines.GeoPair
import Tammes.DegPair
import Tammes.DegCls

/-! # An antipodal pair of vertices of the same degree `k`

A vertex `z` comes with its antipode `τ z`, and their stars are disjoint. Labels: 0 for `z` and `τ z`, 1 for their `2 k` neighbours, 2 for the other vertices of degree at most 5, 3 for the
other ones. Weights, corner prices and convexity by labels, no transfer. `no_pair_of_degree`: no vertex has the degree `k`. The same inequality for one marked vertex is
`Tammes.lt_of_data`; the pair is twice as strong. -/

noncomputable section
namespace Lines
open Finset Tammes Tammes.Hull27 Tammes.CertK
open Tammes.Hull27.Atlas (mem_nbr)
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

open Classical in
/-- the labels for the pair `z, τ z` -/
def labH (T : Atlas N) (τ : Equiv.Perm (Fin N)) (z v : Fin N) : ℕ :=
  if v = z ∨ v = τ z then 0 else if T.edge z v ∨ T.edge (τ z) v then 1 else if (T.nbr v).card < 6 then 2 else 3

/-- the inequalities between integers; all degrees are between `lo` and `hi` -/
def NumH (D : TagData) (N : ℕ) (lam mU m : ℤ) (lo hi k : ℕ) : Prop :=
  (D.b = 0 ∧ D.B = 0) ∧ (∀ l < 4, D.w l ≤ 0) ∧
    (∀ d ≤ hi, lo ≤ d → mU * 10 ^ 6 ≤ D.st lam 1 d ∧ m * 10 ^ 6 ≤ D.st lam (if d < 6 then 2 else 3) d) ∧
    12 * lam * 10 ^ 6 < 2 * D.st lam 0 k + (2 * k * mU + (N - 2 - 2 * k) * m) * 10 ^ 6
instance (D : TagData) (N : ℕ) (lam mU m : ℤ) (lo hi k : ℕ) : Decidable (NumH D N lam mU m lo hi k) := by unfold NumH; infer_instance

theorem no_pair_of_degree (D : TagData) (S : D.Sym) (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (h : ∀ r ∈ D.rows1, Holds c0 r) {lam mU m : ℤ} {lo hi k : ℕ}
    (num : NumH D N lam mU m lo hi k) (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi) (z : Fin N) : (T.nbr z).card ≠ k := by
  classical
  intro hk
  obtain ⟨⟨b0, B0⟩, w0, low, tot⟩ := num
  have r := H.reg
  have h' : ∀ r ∈ D.rows, Holds c0 r := fun r hr => h r (List.mem_cons_of_mem _ hr)
  have o1 : D.Ord c0 1 1 1 := h (D.ordRow 1 1 1) (by simp only [TagData.rows1, List.mem_cons, true_or])
  have hub : D.Hub c0 := TagData.hub_of h'
  have ords : D.Ords c0 := TagData.ords_of h'
  have hub0 : D.Ord c0 0 1 1 := by
    have := hub
    unfold TagData.Hub at this
    unfold TagData.Ord TagData.sd TagData.bal
    simpa [b0, B0, two_mul, add_assoc] using this
  have dis := H.star_disjoint h0 h2 z
  have zt : z ≠ τ z := fun e => H.anti.ne z e.symm
  have a1 {v} (e : T.edge z v) : v ≠ z ∧ v ≠ τ z := ⟨(r.ne e).symm, fun q => H.not_tau h0 h2 z (q ▸ e)⟩
  have a2 {v} (e : T.edge (τ z) v) : v ≠ z ∧ v ≠ τ z := ⟨fun q => H.not_tau h0 h2 z (r.rev (q ▸ e)), (r.ne e).symm⟩
  let l := labH T τ z
  have l0 {v} (h : v = z ∨ v = τ z) : l v = 0 := if_pos h
  have l1 {v} (h : T.edge z v ∨ T.edge (τ z) v) : l v = 1 := by
    have : ¬ (v = z ∨ v = τ z) := by rcases h with h | h; exacts [not_or.mpr (a1 h), not_or.mpr (a2 h)]
    exact (if_neg this).trans (if_pos h)
  have l2 {v} (a : ¬ (v = z ∨ v = τ z)) (b : ¬ (T.edge z v ∨ T.edge (τ z) v)) : l v = if (T.nbr v).card < 6 then 2 else 3 := (if_neg a).trans (if_neg b)
  have l4 : ∀ v, l v < 4 := fun v => by show labH T τ z v < 4; unfold labH; split_ifs <;> omega
  have lpos {v} (a : ¬ (v = z ∨ v = τ z)) : 1 ≤ l v := by
    by_cases b : T.edge z v ∨ T.edge (τ z) v
    · rw [l1 b]
    · rw [l2 a b]; split_ifs <;> omega
  have hubT : ∀ x u y, T.Tri x u y → (x = z ∨ x = τ z) → D.Ord c0 (l x) (l u) (l y) := fun x u y t hx => by
    have e1 : T.edge z u ∨ T.edge (τ z) u := by rcases hx with rfl | rfl; exacts [Or.inl t.xu, Or.inr t.xu]
    have e2 : T.edge z y ∨ T.edge (τ z) y := by rcases hx with rfl | rfl; exacts [Or.inl (r.rev t.yx), Or.inr (r.rev t.yx)]
    rw [l0 hx, l1 e1, l1 e2]; exact hub0
  have o : ∀ x u y, T.Tri x u y → D.Ord c0 (l x) (l u) (l y) := fun x u y t => by
    by_cases hx : x = z ∨ x = τ z
    · exact hubT x u y t hx
    by_cases hu : u = z ∨ u = τ z
    · exact (hubT u y x t.rot hu).rot.rot
    by_cases hy : y = z ∨ y = τ z
    · exact (hubT y x u t.rot.rot hy).rot
    by_cases no : l x = 1 ∧ l u = 1 ∧ l y = 1
    · rw [no.1, no.2.1, no.2.2]; exact o1
    · exact TagData.Ord.of_sorted S ords ⟨lpos hx, by have := l4 x; omega⟩ ⟨lpos hu, by have := l4 u; omega⟩ ⟨lpos hy, by have := l4 y; omega⟩ no
  let A : Finset (Fin N) := {z, τ z}
  let B : Finset (Fin N) := T.nbr z ∪ T.nbr (τ z)
  have mB {v} : v ∈ B ↔ T.edge z v ∨ T.edge (τ z) v := by simp only [B, mem_union, mem_nbr]
  have mA {v} : v ∈ A ↔ v = z ∨ v = τ z := by simp only [A, mem_insert, mem_singleton]
  have q := TagData.labels_le D S h1 b0 B0 w0 (lam := lam) H.toIsHull s l l4 o
    (fun v => (if v ∈ A then D.st lam 0 k - m * 10 ^ 6 else 0) + (if v ∈ B then mU * 10 ^ 6 - m * 10 ^ 6 else 0) + m * 10 ^ 6) fun v => by
      have dv := low _ (deg v).2 (deg v).1
      by_cases hA : v ∈ A
      · have : v ∉ B := fun hB => by
          rcases mA.mp hA with e | e <;> rcases mB.mp hB with f | f
          · exact (a1 f).1 e
          · exact (a2 f).1 e
          · exact (a1 f).2 e
          · exact (a2 f).2 e
        have d : (T.nbr v).card = k := by rcases mA.mp hA with e | e <;> rw [e]; exacts [hk, (H.degree z).trans hk]
        simp only [if_pos hA, if_neg this, l0 (mA.mp hA), d]; linarith
      · by_cases hB : v ∈ B
        · simp only [if_neg hA, if_pos hB, l1 (mB.mp hB)]; linarith [dv.1]
        · simp only [if_neg hA, if_neg hB, l2 (fun h => hA (mA.mpr h)) fun h => hB (mB.mpr h)]; linarith [dv.2]
  have cA : A.card = 2 := card_pair zt
  have cB : B.card = 2 * k := by
    have : Disjoint (T.nbr z) (T.nbr (τ z)) := disjoint_of_subset_left (subset_insert _ _) (disjoint_of_subset_right (subset_insert _ _) dis)
    rw [card_union_of_disjoint this, H.degree, hk]; ring
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const, sum_const, cA, cB, card_univ, Fintype.card_fin] at q
  simp only [nsmul_eq_mul] at q
  push_cast at q
  linarith

end Lines
end
#print axioms Lines.no_pair_of_degree
