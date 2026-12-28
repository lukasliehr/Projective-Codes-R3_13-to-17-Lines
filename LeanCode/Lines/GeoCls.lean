import Lines.GeoEss
import Lines.Price

/-! # No antipodal path of three edges, for a list of degrees

A price table with the labels "degree outside the path" and "degree on the path" (`RingData`) gives an inequality `Cut`: the sum over all vertices of numbers `a d` of the degree `d`, with `s d` instead of
`a d` at the six vertices of the path, plus `e`, is at most 0. Few such inequalities exclude the path `x u y (τ x)` for nearly all pairs (degrees of the `n` lines, degrees of `x u y`): `P3K.p3_of`. -/

/-! ## The functions that the kernel evaluates -/
namespace Lines.P3K
/-- `a`, `s`: lists indexed by the degree -/
structure Cut where
  a : List Int
  s : List Int
  e : Int

def at' (l : List Int) (d : Nat) : Int := l.getD d 0
/-- twice the sum of `a` over the `n` lines: the degrees `dg i`, `q i` lines each -/
def base (k : Cut) (dg q : Nat) : Nat → Int
  | 0 => 0
  | i + 1 => base k dg q i + 2 * (Price.cnt q i : Int) * at' k.a (Price.dgr dg i)
/-- the change at a vertex of the path and at its antipode -/
def dif (k : Cut) (d : Nat) : Int := 2 * (at' k.s d - at' k.a d)
/-- are there enough lines of the degrees `i ≤ j ≤ l`? -/
def room (q i j l : Nat) : Bool :=
  if i = l then Nat.ble 3 (Price.cnt q i) else if i = j then Nat.ble 2 (Price.cnt q i) else if j = l then Nat.ble 2 (Price.cnt q j) else true
/-- the sums of the cuts for one class -/
def bases (ks : List Cut) (c dg q : Nat) : List Int := ks.map fun k => base k dg q c + k.e
def hit (d1 d2 d3 : Nat) : List Cut → List Int → Bool
  | k :: ks, b :: bs => if 0 < b + dif k d1 + dif k d2 + dif k d3 then true else hit d1 d2 d3 ks bs
  | _, _ => false
def tri (ks : List Cut) (bs : List Int) (dg q i j l : Nat) : Bool :=
  Nat.blt (Price.dgr dg i) 4 || (Nat.blt (Price.dgr dg j) 4 || (Nat.blt (Price.dgr dg l) 4 || (!room q i j l || hit (Price.dgr dg i) (Price.dgr dg j) (Price.dgr dg l) ks bs)))
/-- **the test for one class** -/
def chk (ks : List Cut) (c dg q : Nat) : Bool :=
  (List.range c).all fun i => (List.range c).all fun j => Nat.blt j i || (List.range c).all fun l => Nat.blt l j || tri ks (bases ks c dg q) dg q i j l
/-- the class `c, dg, q` has different degrees, all of them in `Ds`, and passes the test -/
def test (Ds : List Nat) (ks : List Cut) (c dg q : Nat) : Bool :=
  ((List.range c).all fun i => Ds.any (Nat.beq (Price.dgr dg i))) && (((List.range c).all fun i => (List.range c).all fun j => Nat.beq i j || !Nat.beq (Price.dgr dg i) (Price.dgr dg j)) && chk ks c dg q)
end Lines.P3K

noncomputable section
namespace Lines
open Finset Tammes Hull27 Hull27.Atlas
open scoped Classical RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {τ : Equiv.Perm (Fin N)}

theorem Ring.four (r : T.Regular) {C : Finset (Fin N)} (K : Ring T C) {v : Fin N} (hv : v ∈ C) : 4 ≤ (T.nbr v).card := by
  have a := RingData.count4 r K hv 1 0
  have b : ∑ u ∈ T.nbr v, (if u ∈ C ∨ T.turn v u ∈ C then (1 : ℝ) else 0) ≤ ∑ _u ∈ T.nbr v, (1 : ℝ) := sum_le_sum fun u _ => by split_ifs <;> norm_num
  rw [a, sum_const, nsmul_eq_mul] at b
  have : (4 : ℝ) ≤ (T.nbr v).card := by linarith
  exact_mod_cast this

theorem RingData.cut_le (D : RingData) (S : D.Sym) (h1 : c0 < 1) {L0 L1 : List ℕ} (h : ∀ r ∈ D.rows L0 L1, Holds c0 r) {l0 l1 : ℕ → ℕ} {a s : ℕ → ℤ} {E : ℤ} {Ds : List ℕ} (hL : 0 ≤ D.L)
    (lab : ∀ d ∈ Ds, l0 d ∈ L0 ∧ D.w (l0 d) ≤ 0 ∧ a d * 10 ^ 6 ≤ D.st0 0 (l0 d) d ∧ (4 ≤ d → l1 d ∈ L1 ∧ D.w (l1 d) ≤ 0 ∧ s d * 10 ^ 6 ≤ D.st1 0 (l1 d) d))
    (H : IsHull T c0 Y R g) (sp : Sep c0 Y) (deg : ∀ v, (T.nbr v).card ∈ Ds) {C : Finset (Fin N)} (K : Ring T C)
    (sum : (E : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ ∑ x ∈ C, ∑ u ∈ T.nbr x, (if u ∈ C then (c0 - ⟪Y x, Y u⟫) / (1 - c0) else 0)) :
    ∑ v, (a (T.nbr v).card : ℝ) + ∑ v ∈ C, ((s (T.nbr v).card : ℝ) - a (T.nbr v).card) + D.L * (E / 10 ^ 6) ≤ 0 := by
  have r := H.sphere.toRegular
  have d4 : ∀ v ∈ C, 4 ≤ (T.nbr v).card := fun v hv => K.four r hv
  let l : Fin N → ℕ := fun v => if v ∈ C then l1 (T.nbr v).card else l0 (T.nbr v).card
  have lC {v} (hv : v ∈ C) : l v ∈ L1 := by simp only [l, if_pos hv]; exact ((lab _ (deg v)).2.2.2 (d4 v hv)).1
  have lO {v} (hv : v ∉ C) : l v ∈ L0 := by simp only [l, if_neg hv]; exact (lab _ (deg v)).1
  have a' := D.ring_le S H sp h1 K l (fun x u y t n1 n2 n3 => by
      by_cases hx : x ∈ C
      · exact RingData.ord1 S h (lC hx) (lO fun k => n1 ⟨hx, k⟩) (lO fun k => n3 ⟨k, hx⟩)
      by_cases hu : u ∈ C
      · exact RingData.ord_rot (RingData.ord_rot (RingData.ord1 S h (lC hu) (lO fun k => n2 ⟨hu, k⟩) (lO hx)))
      by_cases hy : y ∈ C
      · exact RingData.ord_rot (RingData.ord1 S h (lC hy) (lO hx) (lO hu))
      exact RingData.ord0 S h (lO hx) (lO hu) (lO hy))
    fun x u y t hx hu => RingData.edg1 S h (lC hx) (lC hu) (lO (K.no x u y t hx hu))
  have le : ∀ v, ((a (T.nbr v).card : ℝ) + if v ∈ C then (s (T.nbr v).card : ℝ) - a (T.nbr v).card else 0) / 2 ^ 16 ≤ 2 * Real.pi * (D.w (l v) : ℝ)
      - (if v ∈ C then 4 * ((D.r (l v) : ℝ) / 2 ^ 16) + ((T.nbr v).card - 4) * ((D.p (l v) : ℝ) / 2 ^ 16) else (T.nbr v).card * ((D.p (l v) : ℝ) / 2 ^ 16)) := by
    intro v
    by_cases hv : v ∈ C
    · obtain ⟨-, w0, m⟩ := (lab _ (deg v)).2.2.2 (d4 v hv)
      have k := RingData.star_le w0 m
      simp only [l, if_pos hv]
      push_cast at k ⊢
      refine le_trans (le_of_eq (by ring)) (k.trans (le_of_eq (by ring)))
    · obtain ⟨-, w0, m, -⟩ := lab _ (deg v)
      have k := RingData.star_le w0 m
      simp only [l, if_neg hv]
      push_cast at k ⊢
      refine le_trans (le_of_eq (by ring)) (k.trans (le_of_eq (by ring)))
  have b := sum_le_sum fun v (_ : v ∈ univ) => le v
  rw [← sum_div, sum_add_distrib, sum_ite_mem, univ_inter] at b
  have e := mul_le_mul_of_nonneg_left sum (show (0 : ℝ) ≤ D.L by exact_mod_cast hL)
  have f := add_le_add b e
  have f := f.trans a'
  have q : (0 : ℝ) < 2 ^ 16 := by norm_num
  rw [show ∀ x y z : ℝ, x / 2 ^ 16 + y * (z / 10 ^ 6 / 2 ^ 16) = (x + y * (z / 10 ^ 6)) / 2 ^ 16 by intro x y z; ring, div_le_iff₀ q, zero_mul] at f
  exact f

namespace P3K
open Price

/-- the inequality `k` holds at every path of three edges from a vertex to its antipode, if the degrees are in `Ds` -/
def Valid (τ : Equiv.Perm (Fin N)) (c0 : ℝ) (Ds : List ℕ) (k : Cut) : Prop :=
  ∀ (T : Atlas N) (Y : Fin N → V) (R g : Fin N → Fin N → ℝ), IsHullA τ T c0 Y R g → Sep c0 Y → (∀ v, (T.nbr v).card ∈ Ds) → ∀ x u y, T.edge x u → T.edge u y → T.edge y (τ x) →
    ∑ v, at' k.a (T.nbr v).card + (dif k (T.nbr x).card + dif k (T.nbr u).card + dif k (T.nbr y).card) + k.e ≤ 0

/-- the numbers of the cut are those of the table: labels `d - 3` outside the path and `d + 4` on it -/
def fromTab (D : RingData) (L0 L1 Ds : List ℕ) (E : ℤ) (k : Cut) : Prop :=
  0 ≤ D.L ∧ k.e * 10 ^ 6 ≤ D.L * E ∧ ∀ d ∈ Ds, d - 3 ∈ L0 ∧ D.w (d - 3) ≤ 0 ∧ at' k.a d * 10 ^ 6 ≤ D.st0 0 (d - 3) d ∧ (4 ≤ d → d + 4 ∈ L1 ∧ D.w (d + 4) ≤ 0 ∧ at' k.s d * 10 ^ 6 ≤ D.st1 0 (d + 4) d)

theorem valid (D : RingData) (S : D.Sym) (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) {L0 L1 Ds : List ℕ} (h : ∀ r ∈ D.rows L0 L1, Holds c0 r) {E : ℤ} {k : Cut}
    (num : fromTab D L0 L1 Ds E k) (hE : (E : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ 4 * ((3 * c0 - 3 / 2) / (1 - c0))) : Valid τ c0 Ds k := by
  intro T Y R g H s deg x u y xu uy yx
  obtain ⟨hL, he, lab⟩ := num
  have a := (D.cut_le S h1 h hL lab H.toIsHull s deg (H.hex_ring h0 h2 xu uy yx) (E := E) (hE.trans ?_))
  · have six : ∑ v ∈ hex τ x u y, ((at' k.s (T.nbr v).card : ℝ) - at' k.a (T.nbr v).card) = (dif k (T.nbr x).card + dif k (T.nbr u).card + dif k (T.nbr y).card : ℤ) := by
      have nd : [x, u, y, τ x, τ u, τ y].Nodup := by
        have : ([x, u, y, τ x, τ u, τ y].toFinset).card = [x, u, y, τ x, τ u, τ y].length := by
          rw [show [x, u, y, τ x, τ u, τ y].toFinset = hex τ x u y by simp [hex], H.hex_card h0 h2 xu uy yx]; rfl
        exact Multiset.coe_nodup.mp ((Multiset.toFinset_card_eq_card_iff_nodup (m := (↑[x, u, y, τ x, τ u, τ y] : Multiset (Fin N)))).mp this)
      rw [show hex τ x u y = [x, u, y, τ x, τ u, τ y].toFinset by simp [hex], List.sum_toFinset _ nd]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, H.degree, dif]
      push_cast; ring
    rw [six] at a
    have e : (k.e : ℝ) ≤ D.L * (E / 10 ^ 6) := by
      have : (k.e : ℝ) * 10 ^ 6 ≤ D.L * E := by exact_mod_cast he
      rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]; exact this
    have : ((∑ v, at' k.a (T.nbr v).card + (dif k (T.nbr x).card + dif k (T.nbr u).card + dif k (T.nbr y).card) + k.e : ℤ) : ℝ) ≤ 0 := by
      push_cast at a ⊢; linarith
    exact_mod_cast this
  · rw [H.hex_total h0 h2 xu uy yx (fun x u => (c0 - ⟪Y x, Y u⟫) / (1 - c0)) (fun x u => by rw [real_inner_comm]) (fun x u => by rw [H.anti.prod])]
    have p := H.path3 s.1 h0 h2 xu uy yx
    have cv : 0 < 1 - c0 := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) cv.le

/-! ## From the test of a class to the path -/

theorem base_eq (k : Cut) (dg q : ℕ) : ∀ c, base k dg q c = ∑ i ∈ range c, 2 * (cnt q i : ℤ) * at' k.a (dgr dg i)
  | 0 => rfl
  | c + 1 => by rw [sum_range_succ, ← base_eq k dg q c]; rfl

theorem sum_class {c dg q : ℕ} (cl : IsClass T c dg q) (inj : ∀ i < c, ∀ j < c, dgr dg i = dgr dg j → i = j) (f : ℕ → ℤ) :
    ∑ v, f (T.nbr v).card = ∑ i ∈ range c, 2 * (cnt q i : ℤ) * f (dgr dg i) := by
  have e : ∀ v, f (T.nbr v).card = ∑ i ∈ range c, if (T.nbr v).card = dgr dg i then f (dgr dg i) else 0 := fun v => by
    obtain ⟨i, hi, h⟩ := cl.1 v
    rw [sum_eq_single_of_mem i (mem_range.mpr hi), if_pos h, h]
    intro j hj ne
    exact if_neg fun h' => ne (inj j (mem_range.mp hj) i hi (h'.symm.trans h))
  rw [sum_congr rfl fun v _ => e v, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, sum_const, cl.2 i (mem_range.mp hi), nsmul_eq_mul]
  push_cast; ring

theorem hit_ok {d1 d2 d3 c dg q : ℕ} : ∀ {ks : List Cut}, hit d1 d2 d3 ks (bases ks c dg q) = true → ∃ k ∈ ks, 0 < base k dg q c + k.e + dif k d1 + dif k d2 + dif k d3
  | [], h => by simp [hit] at h
  | k :: ks, h => by
    have h : (if 0 < base k dg q c + k.e + dif k d1 + dif k d2 + dif k d3 then true else hit d1 d2 d3 ks (bases ks c dg q)) = true := h
    split_ifs at h with p
    · exact ⟨k, List.mem_cons_self, p⟩
    · obtain ⟨k', m, p⟩ := hit_ok h
      exact ⟨k', List.mem_cons_of_mem _ m, p⟩

theorem all_of {c : ℕ} {f : ℕ → Bool} (h : (List.range c).all f = true) {i : ℕ} (hi : i < c) : f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem chk_ok {ks : List Cut} {c dg q : ℕ} (ok : chk ks c dg q = true) (i j l : ℕ) :
    i < c → j < c → l < c → (∀ m, (if i = m then 1 else 0) + (if j = m then 1 else 0) + (if l = m then 1 else 0) ≤ cnt q m) → 4 ≤ dgr dg i → 4 ≤ dgr dg j → 4 ≤ dgr dg l →
      ∃ k ∈ ks, 0 < base k dg q c + k.e + (dif k (dgr dg i) + dif k (dgr dg j) + dif k (dgr dg l)) := by
  refine of_sorted3 (Q := fun i j l => i < c → j < c → l < c → (∀ m, (if i = m then 1 else 0) + (if j = m then 1 else 0) + (if l = m then 1 else 0) ≤ cnt q m) → 4 ≤ dgr dg i → 4 ≤ dgr dg j →
      4 ≤ dgr dg l → ∃ k ∈ ks, 0 < base k dg q c + k.e + (dif k (dgr dg i) + dif k (dgr dg j) + dif k (dgr dg l))) (fun i j l h a b d m x y z => ?_) (fun i j l h a b d m x y z => ?_)
    (fun i j l ij jl a b d m x y z => ?_) i j l
  · obtain ⟨k, hk, p⟩ := h d a b (fun t => by have := m t; omega) z x y
    exact ⟨k, hk, by linarith⟩
  · obtain ⟨k, hk, p⟩ := h d b a (fun t => by have := m t; omega) z y x
    exact ⟨k, hk, by linarith⟩
  · have t := all_of (all_of (all_of ok a) b |> fun h => by
      rw [Bool.or_eq_true] at h; exact h.resolve_left (by simpa [Nat.blt_eq] using ij)) d
    rw [Bool.or_eq_true] at t
    have t := t.resolve_left (by simpa [Nat.blt_eq] using jl)
    unfold tri at t
    have n4 : ∀ {t : ℕ}, 4 ≤ t → Nat.blt t 4 = false := fun h => by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
    have rm : room q i j l = true := by
      have mi := m i
      have mj := m j
      unfold room
      split_ifs with h1 h2 h3
      · subst h1
        have : j = i := le_antisymm jl ij
        subst this
        simp only [if_true] at mi; exact Nat.ble_eq.mpr (by omega)
      · subst h2; simp only [if_true] at mi; exact Nat.ble_eq.mpr (by omega)
      · subst h3; simp only [if_true] at mj; exact Nat.ble_eq.mpr (by omega)
      · rfl
    rw [n4 x, n4 y, n4 z, rm] at t
    simp only [Bool.false_or, Bool.not_true] at t
    obtain ⟨k, hk, p⟩ := hit_ok t
    exact ⟨k, hk, by linarith⟩

/-- **No antipodal path of three edges in a class that passes the test** -/
theorem p3_of {ks : List Cut} {Ds : List ℕ} (h0 : 0 ≤ c0) (h2 : 1 ≤ 2 * c0 ^ 2) (val : ∀ k ∈ ks, Valid τ c0 Ds k) {c dg q : ℕ} (cl : IsClass T c dg q) (inj : ∀ i < c, ∀ j < c, dgr dg i = dgr dg j → i = j)
    (hD : ∀ i < c, dgr dg i ∈ Ds) (ok : chk ks c dg q = true) (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y)
    (x u y : Fin N) (xu : T.edge x u) (uy : T.edge u y) : ¬ T.edge y (τ x) := fun yx => by
  have d4 {v : Fin N} (hv : v ∈ hex τ x u y) : 4 ≤ (T.nbr v).card := (H.hex_ring h0 h2 xu uy yx).four H.reg hv
  obtain ⟨i, hi, di⟩ := cl.1 x
  obtain ⟨j, hj, dj⟩ := cl.1 u
  obtain ⟨l, hl, dl⟩ := cl.1 y
  have cn : ∀ m, (if i = m then 1 else 0) + (if j = m then 1 else 0) + (if l = m then 1 else 0) ≤ cnt q m := fun m => by
    by_cases hm : m < c
    · have nd : [x, u, y, τ x, τ u, τ y].Nodup := by
        have : ([x, u, y, τ x, τ u, τ y].toFinset).card = [x, u, y, τ x, τ u, τ y].length := by
          rw [show [x, u, y, τ x, τ u, τ y].toFinset = hex τ x u y by simp [hex], H.hex_card h0 h2 xu uy yx]; rfl
        exact Multiset.coe_nodup.mp ((Multiset.toFinset_card_eq_card_iff_nodup (m := (↑[x, u, y, τ x, τ u, τ y] : Multiset (Fin N)))).mp this)
      have t : ∑ v ∈ hex τ x u y, (if (T.nbr v).card = dgr dg m then 1 else 0) = 2 * ((if i = m then 1 else 0) + (if j = m then 1 else 0) + (if l = m then 1 else 0)) := by
        rw [show hex τ x u y = [x, u, y, τ x, τ u, τ y].toFinset by simp [hex], List.sum_toFinset _ nd]
        have q : ∀ i < c, (dgr dg i = dgr dg m ↔ i = m) := fun i hi => ⟨inj i hi m hm, fun h => by rw [h]⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, H.degree, di, dj, dl, q i hi, q j hj, q l hl]
        omega
      have t' : ∑ v ∈ hex τ x u y, (if (T.nbr v).card = dgr dg m then 1 else 0) ≤ ∑ v, (if (T.nbr v).card = dgr dg m then 1 else 0) := sum_le_sum_of_subset (subset_univ _)
      rw [t, ← card_filter, cl.2 m hm] at t'
      omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  obtain ⟨k, hk, p⟩ := chk_ok ok i j l hi hj hl cn (di ▸ d4 (by simp [hex])) (dj ▸ d4 (by simp [hex])) (dl ▸ d4 (by simp [hex]))
  have v := val k hk T Y R g H s (fun v => by obtain ⟨i, hi, h⟩ := cl.1 v; rw [h]; exact hD i hi) x u y xu uy yx
  rw [di, dj, dl, sum_class cl inj, ← base_eq] at v
  linarith

/-- the form for the search -/
theorem p3_test {ks : List Cut} {Ds : List ℕ} (h0 : 0 ≤ c0) (h2 : 1 ≤ 2 * c0 ^ 2) (val : ∀ k ∈ ks, Valid τ c0 Ds k) {c dg q : ℕ} (ok : test Ds ks c dg q = true) (cl : IsClass T c dg q) (H : IsHullA τ T c0 Y R g)
    (s : Sep c0 Y) (x u y : Fin N) (xu : T.edge x u) (uy : T.edge u y) : ¬ T.edge y (τ x) := by
  unfold test at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨o1, o2, o3⟩ := ok
  refine p3_of h0 h2 val cl (fun i hi j hj e => ?_) (fun i hi => ?_) o3 H s x u y xu uy
  · have t := all_of (all_of o2 hi) hj
    rw [e, Bool.or_eq_true] at t
    exact Nat.eq_of_beq_eq_true (t.resolve_right (by simp))
  · obtain ⟨d, hd, e⟩ := List.any_eq_true.mp (all_of o1 hi)
    rw [Nat.eq_of_beq_eq_true e]; exact hd

end P3K
end Lines
#print axioms Lines.P3K.p3_test
#print axioms Lines.P3K.p3_of
#print axioms Lines.P3K.valid
