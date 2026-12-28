import Lines.DegLab
import Tammes.DegOpen

/-! # The degrees around a vertex of degree 3, for antipodal points

`no_link`: one inequality with separate labels 1, 2, 3 for the neighbours of `z` (and their antipodes) excludes given degrees `a`, `b`, `c`. `links`: a list of inequalities, each used for several
triples and in every order, leaves the triples of a list `op`. -/

noncomputable section
namespace Lines
open Finset Tammes Tammes.Hull27 Tammes.CertK
open Tammes.Hull27.Atlas (mem_nbr)
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

namespace HubL
variable (D : HubL)

/-- the inequalities between integers that do not depend on the degrees of the neighbours; `M`: a bound for the vertices that are not neighbours -/
def Pre3 (lam M : ℤ) (lo hi : ℕ) : Prop :=
  D.m = 3 ∧ (∀ i < 6, D.w.getD i 0 ≤ 0) ∧ ∀ e ≤ hi, lo ≤ e → M * 10 ^ 6 ≤ D.st lam (if e < 6 then 4 else 5) e
instance (lam M : ℤ) (lo hi : ℕ) : Decidable (D.Pre3 lam M lo hi) := by unfold Pre3; infer_instance
def Num3 (N : ℕ) (lam M : ℤ) (a b c : ℕ) : Prop :=
  12 * lam * 10 ^ 6 < 2 * (D.st lam 0 3 + (D.st lam 1 a + (D.st lam 2 b + D.st lam 3 c))) + (N - 8) * (M * 10 ^ 6)
instance (N : ℕ) (lam M : ℤ) (a b c : ℕ) : Decidable (D.Num3 N lam M a b c) := by unfold Num3; infer_instance

theorem no_link (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (hN : 5 ≤ N) {lam M : ℤ} {lo hi a b c : ℕ} (pre : D.Pre3 lam M lo hi) (num : D.Num3 N lam M a b c)
    (rows : ∀ r ∈ D.rows 2, Holds c0 r) (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi) {z A B C : Fin N}
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (hn : T.nbr z = {A, B, C}) (ha : (T.nbr A).card = a) (hb : (T.nbr B).card = b) (hc : (T.nbr C).card = c) : False := by
  classical
  obtain ⟨m3, w0, low⟩ := pre
  have h3 : (T.nbr z).card = 3 := by rw [hn]; exact card_eq_three.mpr ⟨A, B, C, ab, ac, bc, rfl⟩
  have r := H.reg
  have inv := H.anti.inv
  have eA {v} : T.edge z v ↔ v = A ∨ v = B ∨ v = C := by rw [← mem_nbr, hn]; simp
  have eT {v} : T.edge (τ z) v ↔ τ v = A ∨ τ v = B ∨ τ v = C := by rw [← H.edge_swap, eA]
  -- a neighbour of `z` is not antipodal to a neighbour
  have no {v w} (hv : T.edge z v) (hw : T.edge z w) : τ v ≠ w := fun e => by
    have hw' : T.edge (τ z) v := H.edge_swap.mp (e ▸ hw)
    exact disjoint_left.mp (H.star_disjoint h0 h2 z) (mem_insert_of_mem (mem_nbr.mpr hv)) (mem_insert_of_mem (mem_nbr.mpr hw'))
  have zA : T.edge z A := eA.mpr (Or.inl rfl)
  have zB : T.edge z B := eA.mpr (Or.inr (Or.inl rfl))
  have zC : T.edge z C := eA.mpr (Or.inr (Or.inr rfl))
  let κ : Fin N → ℕ := fun v => if v = A ∨ τ v = A then 1 else if v = B ∨ τ v = B then 2 else if v = C ∨ τ v = C then 3 else if (T.nbr v).card < 6 then 0 else 1
  have kO {v} (e : ¬ (T.edge z v ∨ T.edge (τ z) v)) : κ v = if (T.nbr v).card < 6 then 0 else 1 := by
    rw [eA, eT] at e
    simp only [κ]
    rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
  have kA : κ A = 1 := if_pos (Or.inl rfl)
  have kA' : κ (τ A) = 1 := if_pos (Or.inr (inv A))
  have kB : κ B = 2 := (if_neg (by rintro (e | e); exacts [ab e.symm, no zB zA e])).trans (if_pos (Or.inl rfl))
  have kB' : κ (τ B) = 2 := (if_neg (by rintro (e | e); exacts [no zB zA e, ab ((inv B).symm.trans e).symm])).trans (if_pos (Or.inr (inv B)))
  have kC : κ C = 3 := (if_neg (by rintro (e | e); exacts [ac e.symm, no zC zA e])).trans ((if_neg (by rintro (e | e); exacts [bc e.symm, no zC zB e])).trans (if_pos (Or.inl rfl)))
  have kC' : κ (τ C) = 3 := (if_neg (by rintro (e | e); exacts [no zC zA e, ac ((inv C).symm.trans e).symm])).trans
    ((if_neg (by rintro (e | e); exacts [no zC zB e, bc ((inv C).symm.trans e).symm])).trans (if_pos (Or.inr (inv C))))
  have q := D.sum h0 h1 h2 H s h3 (fun _ _ a b e => r.rim_three h3 a b e) (fun _ _ _ t => H.toIsHull.three_link hN h3 t) (fun _ => far_three h0 h2 H h3) κ
    (fun _ D hD x u hx hu ne e => by
      have cs : ∀ {x}, T.edge D x → (x = A ∧ κ x = 1 ∨ x = B ∧ κ x = 2 ∨ x = C ∧ κ x = 3) ∧ D = z ∨ (x = τ A ∧ κ x = 1 ∨ x = τ B ∧ κ x = 2 ∨ x = τ C ∧ κ x = 3) ∧ D = τ z := fun {x} hx => by
        rcases hD with rfl | rfl
        · left; refine ⟨?_, rfl⟩
          rcases eA.mp hx with rfl | rfl | rfl
          exacts [Or.inl ⟨rfl, kA⟩, Or.inr (Or.inl ⟨rfl, kB⟩), Or.inr (Or.inr ⟨rfl, kC⟩)]
        · right; refine ⟨?_, rfl⟩
          have q : ∀ {v w}, τ v = w → v = τ w := fun e => by rw [← e, inv]
          rcases eT.mp hx with h | h | h <;> rw [q h]
          exacts [Or.inl ⟨rfl, kA'⟩, Or.inr (Or.inl ⟨rfl, kB'⟩), Or.inr (Or.inr ⟨rfl, kC'⟩)]
      have zt : z ≠ τ z := fun e => H.anti.ne z e.symm
      rcases cs hx with ⟨a, d⟩ | ⟨a, d⟩ <;> rcases cs hu with ⟨b, d'⟩ | ⟨b, d'⟩
      · rcases a with a | a | a <;> rcases b with b | b | b <;> first | exact ne (a.1.trans b.1.symm) | (rw [a.2, b.2] at e; omega)
      · exact zt (d.symm.trans d')
      · exact zt (d'.symm.trans d)
      · rcases a with a | a | a <;> rcases b with b | b | b <;> first | exact ne (a.1.trans b.1.symm) | (rw [a.2, b.2] at e; omega)) (k := 2)
    (fun v e => by
      have e' : v = A ∨ v = B ∨ v = C ∨ v = τ A ∨ v = τ B ∨ v = τ C := by
        rcases e with e | e
        · rcases eA.mp e with h | h | h <;> tauto
        · rcases eT.mp e with h | h | h <;> (rw [← h, inv]; tauto)
      rw [m3]
      rcases e' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [kA, kB, kC, kA', kB', kC'] <;> omega)
    (fun v _ e => by rw [kO e]; split_ifs <;> omega) rows (fun i hi => w0 i (by omega)) lam (M * 10 ^ 6) (fun v => D.st lam (κ v) (T.nbr v).card) (fun _ _ => le_rfl) fun v _ e => by
      have := low _ (deg v).2 (deg v).1
      rw [kO e, m3]
      by_cases c : (T.nbr v).card < 6
      · rw [if_pos c] at this ⊢; exact this
      · rw [if_neg c] at this ⊢; exact this
  rw [hn, sum_insert (by simp [ab, ac]), sum_pair bc] at q
  simp only [kA, kB, kC, kA', kB', kC', H.degree, ha, hb, hc] at q
  unfold Num3 at num
  push_cast at q
  linarith

/-- one of the orders of the three neighbours is excluded -/
def Any (N : ℕ) (lam M : ℤ) (a b c : ℕ) : Prop :=
  D.Num3 N lam M a b c ∨ D.Num3 N lam M a c b ∨ D.Num3 N lam M b a c ∨ D.Num3 N lam M b c a ∨ D.Num3 N lam M c a b ∨ D.Num3 N lam M c b a
instance (N : ℕ) (lam M : ℤ) (a b c : ℕ) : Decidable (D.Any N lam M a b c) := by unfold Any; infer_instance
end HubL

/-- every sorted triple of degrees between `low` and `hi` is in `op` or excluded by one of the inequalities -/
def covOK (N : ℕ) (L : List (HubL × ℤ × ℤ)) (op : List (ℕ × ℕ × ℕ)) (low hi : ℕ) : Bool :=
  (List.range (hi + 1)).all fun a => (List.range (hi + 1)).all fun b => (List.range (hi + 1)).all fun c =>
    !(Nat.ble low a && (Nat.ble a b && Nat.ble b c)) || (decide ((a, b, c) ∈ op) || L.any fun d => decide (d.1.Any N d.2.1 d.2.2 a b c))
theorem covOK_sound {L : List (HubL × ℤ × ℤ)} {op : List (ℕ × ℕ × ℕ)} {low hi : ℕ} (h : covOK N L op low hi = true) {a b c : ℕ} (l : low ≤ a) (ab : a ≤ b) (bc : b ≤ c) (ch : c ≤ hi) :
    (a, b, c) ∈ op ∨ ∃ d ∈ L, d.1.Any N d.2.1 d.2.2 a b c := by
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  rw [Nat.ble_eq.mpr l, Nat.ble_eq.mpr ab, Nat.ble_eq.mpr bc] at this
  simpa using this

/-- **The degrees around a vertex of degree 3.** `low`: a bound for the degrees of its neighbours. -/
theorem links (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (hN : 5 ≤ N) (L : List (HubL × ℤ × ℤ)) {lo hi low : ℕ} (op : List (ℕ × ℕ × ℕ)) (pre : ∀ d ∈ L, d.1.Pre3 d.2.1 d.2.2 lo hi)
    (rows : ∀ d ∈ L, ∀ r ∈ d.1.rows 2, Holds c0 r)
    (cov : covOK N L op low hi = true)
    (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi) {z : Fin N} (h3 : (T.nbr z).card = 3) (ge : ∀ v, T.edge z v → low ≤ (T.nbr v).card) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr z = {A, B, C} ∧ ((T.nbr A).card, (T.nbr B).card, (T.nbr C).card) ∈ op := by
  classical
  obtain ⟨A, B, C, ab, ac, bc, hn, o1, o2⟩ := LinkData.order3 h3
  refine ⟨A, B, C, ab, ac, bc, hn, ?_⟩
  rcases covOK_sound cov (ge A (by rw [← mem_nbr, hn]; simp)) o1 o2 (deg C).2 with h | ⟨d, hd, h⟩
  · exact h
  exfalso
  have key : ∀ {A B C : Fin N}, A ≠ B → A ≠ C → B ≠ C → T.nbr z = {A, B, C} → ¬ d.1.Num3 N d.2.1 d.2.2 (T.nbr A).card (T.nbr B).card (T.nbr C).card := fun ab ac bc hn num =>
    d.1.no_link h0 h1 h2 hN (pre d hd) num (rows d hd) H s deg ab ac bc hn rfl rfl rfl
  have p (X Y Z : Fin N) (h : ({A, B, C} : Finset (Fin N)) = {X, Y, Z}) : T.nbr z = {X, Y, Z} := hn.trans h
  rcases h with h | h | h | h | h | h
  · exact key ab ac bc hn h
  · exact key ac ab bc.symm (p _ _ _ (by ext; simp; tauto)) h
  · exact key ab.symm bc ac (p _ _ _ (by ext; simp; tauto)) h
  · exact key bc ab.symm ac.symm (p _ _ _ (by ext; simp; tauto)) h
  · exact key ac.symm bc.symm ab (p _ _ _ (by ext; simp; tauto)) h
  · exact key bc.symm ac.symm ab.symm (p _ _ _ (by ext; simp; tauto)) h

end Lines
#print axioms Lines.links
