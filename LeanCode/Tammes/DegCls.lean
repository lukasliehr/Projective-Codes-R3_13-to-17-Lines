import Tammes.DegPair

/-! # Several vertices of high degree

Four labels, weights, corner prices and convexity by labels, no transfer. `labels_le`: the sum of the stars for every labelling with 0 to 3. `no_two`: not two vertices with the degrees
`k0` and `k1` (they have the labels 2 and 3; the others the label 0 for degree at most 5, else 1; `no_pair` treats only equal degrees). `no_three_big`: not three vertices of degree `k`
(label 2). -/

noncomputable section
namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

namespace TagData
/-- the triples of labels of the tiles: `t` says that the labels 2 and 3 occur only once -/
def prod4 : List (ℕ × ℕ × ℕ) := (List.range 4).flatMap fun i => (List.range 4).flatMap fun j => (List.range 4).map fun k => (i, j, k)
def ok3 (t : Bool) (f : ℕ × ℕ × ℕ) : Bool :=
  if t then decide (¬ (f.1 = f.2.1 ∧ 2 ≤ f.1) ∧ ¬ (f.1 = f.2.2 ∧ 2 ≤ f.1) ∧ ¬ (f.2.1 = f.2.2 ∧ 2 ≤ f.2.1)) else decide (f.1 < 3 ∧ f.2.1 < 3 ∧ f.2.2 < 3)
def lab3 (t : Bool) : List (ℕ × ℕ × ℕ) := prod4.filter (ok3 t)
def rowsL (D : TagData) (t : Bool) : List Row := (lab3 t).map fun f => D.ordRow f.1 f.2.1 f.2.2
theorem mem_lab3 {t : Bool} {i j k : ℕ} (hi : i < 4) (hj : j < 4) (hk : k < 4) (h : ok3 t (i, j, k) = true) : (i, j, k) ∈ lab3 t := by
  refine List.mem_filter.mpr ⟨?_, h⟩
  simp only [prod4, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨i, hi, j, hj, k, hk, rfl⟩
theorem ordL (D : TagData) {t : Bool} (h : ∀ r ∈ D.rowsL t, Holds c0 r) {i j k : ℕ} (hf : (i, j, k) ∈ lab3 t) : D.Ord c0 i j k := by
  have m : D.ordRow i j k ∈ D.rowsL t := by
    unfold rowsL
    rw [List.mem_map]
    exact ⟨(i, j, k), hf, rfl⟩
  have := h _ m
  exact this

/-- the inequalities between integers: `m` a lower bound for every star of a vertex that is not marked, of degree `lo` to `hi` -/
def NumL (D : TagData) (lam m : ℤ) (lo hi : ℕ) : Prop :=
  D.b = 0 ∧ D.B = 0 ∧ (∀ l < 4, D.w l ≤ 0) ∧ ∀ d ≤ hi, lo ≤ d → m * 10 ^ 6 ≤ D.st lam (if d < 6 then 0 else 1) d
instance (D : TagData) (lam m : ℤ) (lo hi : ℕ) : Decidable (D.NumL lam m lo hi) := by unfold NumL; infer_instance

theorem labels_le (D : TagData) (S : D.Sym) (h1 : c0 < 1) (b0 : D.b = 0) (B0 : D.B = 0) (w0 : ∀ l < 4, D.w l ≤ 0) {lam : ℤ} (H : IsHull T c0 Y R g) (s : Sep c0 Y)
    (l : Fin N → ℕ) (l4 : ∀ v, l v < 4) (o : ∀ x u y, T.Tri x u y → D.Ord c0 (l x) (l u) (l y)) (z : Fin N → ℤ) (hz : ∀ v, z v ≤ D.st lam (l v) (T.nbr v).card) :
    ∑ v, z v ≤ 12 * lam * 10 ^ 6 := by
  classical
  have S0 := TagData.sum_labels H s h1 l S b0 B0 fun x u y t => o x u y t
  have dg := H.darts
  have le : ∀ v, (z v : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ 2 * Real.pi * (D.w (l v) : ℝ) - (T.nbr v).card * ((D.p (l v) : ℝ) / 2 ^ 16) + (lam : ℝ) / 2 ^ 16 * (6 - (T.nbr v).card) :=
    fun v => TagData.st_le (D := D) (w0 _ (l4 v)) (hz v)
  have b' : ∑ v, (lam : ℝ) / 2 ^ 16 * (6 - ((T.nbr v).card : ℝ)) = 12 * ((lam : ℝ) / 2 ^ 16) := by
    rw [← mul_sum, sum_sub_distrib, dg]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have q := sum_le_sum fun v (_ : v ∈ univ) => le v
  simp only [sum_add_distrib, b'] at q
  rw [← sum_div, ← sum_div] at q
  have t : (∑ v, (z v : ℝ)) / 10 ^ 6 / 2 ^ 16 ≤ 12 * ((lam : ℝ) / 2 ^ 16) := by linarith
  rw [div_div, div_le_iff₀ (by norm_num)] at t
  have t' : (∑ v, (z v : ℝ)) ≤ 12 * lam * 10 ^ 6 := by
    have : 12 * ((lam : ℝ) / 2 ^ 16) * (10 ^ 6 * 2 ^ 16) = 12 * lam * 10 ^ 6 := by ring
    linarith
  exact_mod_cast t'

theorem sum_marked (Z : Finset (Fin N)) (f : Fin N → ℤ) (M : ℤ) : ∑ v, (if v ∈ Z then f v else M) = ∑ v ∈ Z, (f v - M) + N * M := by
  classical
  have : ∀ v, (if v ∈ Z then f v else M) = (if v ∈ Z then f v - M else 0) + M := fun v => by split_ifs <;> ring
  simp only [this, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Not two vertices of the degrees `k0` and `k1`** -/
theorem no_two (D : TagData) (S : D.Sym) (h1 : c0 < 1) (h : ∀ r ∈ D.rowsL true, Holds c0 r) {lam m : ℤ} {lo hi : ℕ} (num : D.NumL lam m lo hi) {k0 k1 : ℕ}
    (tot : 12 * lam * 10 ^ 6 < D.st lam 2 k0 + D.st lam 3 k1 + (N - 2) * (m * 10 ^ 6)) (H : IsHull T c0 Y R g) (s : Sep c0 Y)
    (deg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi) {a b : Fin N} (ha : (T.nbr a).card = k0) (hb : (T.nbr b).card = k1) : a = b := by
  classical
  by_contra ne
  obtain ⟨b0, B0, w0, low⟩ := num
  have r := H.sphere.toRegular
  let l : Fin N → ℕ := fun v => if v = a then 2 else if v = b then 3 else if (T.nbr v).card < 6 then 0 else 1
  have l4 : ∀ v, l v < 4 := fun v => by simp only [l]; split_ifs <;> omega
  have l2 : ∀ x u, x ≠ u → ¬ (l x = l u ∧ 2 ≤ l x) := fun x u xu => by
    simp only [l]
    split_ifs with e1 e2 e3 e4 e5 e6 <;> first | omega | exact fun _ => xu (e1.trans e2.symm) | exact fun _ => xu (by simp_all)
  have q := labels_le D S h1 b0 B0 w0 (lam := lam) H s l l4 (fun x u y t => ordL D h (mem_lab3 (t := true) (l4 x) (l4 u) (l4 y) (by
      unfold ok3; rw [if_pos rfl]; exact decide_eq_true ⟨l2 x u (r.ne t.xu), l2 x y (r.ne t.yx).symm, l2 u y (r.ne t.uy)⟩)))
    (fun v => if v ∈ ({a, b} : Finset (Fin N)) then D.st lam (l v) (T.nbr v).card else m * 10 ^ 6) fun v => by
      split_ifs with hv
      · exact le_rfl
      · simp only [mem_insert, mem_singleton, not_or] at hv
        have := low _ (deg v).2 (deg v).1
        simpa only [l, if_neg hv.1, if_neg hv.2] using this
  rw [sum_marked, sum_pair ne, ha, hb] at q
  have la : l a = 2 := if_pos rfl
  have lb : l b = 3 := (if_neg (Ne.symm ne)).trans (if_pos rfl)
  rw [la, lb] at q
  linarith

/-- **Not three vertices of degree `k`** -/
theorem no_three_big (D : TagData) (S : D.Sym) (h1 : c0 < 1) (h : ∀ r ∈ D.rowsL false, Holds c0 r) {lam m : ℤ} {lo hi : ℕ} (num : D.NumL lam m lo hi) {k : ℕ}
    (tot : 12 * lam * 10 ^ 6 < 3 * D.st lam 2 k + (N - 3) * (m * 10 ^ 6)) (H : IsHull T c0 Y R g) (s : Sep c0 Y)
    (deg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi) {a b c : Fin N} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : (T.nbr a).card = k) (hb : (T.nbr b).card = k)
    (hc : (T.nbr c).card = k) : False := by
  classical
  obtain ⟨b0, B0, w0, low⟩ := num
  let l : Fin N → ℕ := fun v => if v ∈ ({a, b, c} : Finset (Fin N)) then 2 else if (T.nbr v).card < 6 then 0 else 1
  have l3 : ∀ v, l v < 3 := fun v => by simp only [l]; split_ifs <;> omega
  have l4 : ∀ v, l v < 4 := fun v => (l3 v).trans (by omega)
  have q := labels_le D S h1 b0 B0 w0 (lam := lam) H s l l4 (fun x u y _ => ordL D h (mem_lab3 (t := false) (l4 x) (l4 u) (l4 y) (by
      unfold ok3; rw [if_neg (by decide)]; exact decide_eq_true ⟨l3 x, l3 u, l3 y⟩)))
    (fun v => if v ∈ ({a, b, c} : Finset (Fin N)) then D.st lam 2 (T.nbr v).card else m * 10 ^ 6) fun v => by
      by_cases hv : v ∈ ({a, b, c} : Finset (Fin N))
      · simp only [l, if_pos hv]; exact le_rfl
      · have := low _ (deg v).2 (deg v).1
        simpa only [l, if_neg hv] using this
  rw [sum_marked, sum_insert (by simp [ab, ac]), sum_pair bc, ha, hb, hc] at q
  linarith

end TagData
end Tammes
#print axioms Tammes.TagData.no_two
#print axioms Tammes.TagData.no_three_big
