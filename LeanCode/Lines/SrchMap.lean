import Lines.SrchMapK
import Lines.GenEnd

/-! # The fast test for the list of triangulations is sufficient -/

noncomputable section
namespace Lines.Gen
open Lines.Pair Tammes Tammes.Hull27
open Tammes.CertK (fin)
variable {N n : ℕ} [NeZero N]

theorem distinct_of : ∀ {l : List ℕ} {M : ℕ}, l.Nodup → (∀ c ∈ l, M.testBit c = false) → distinct M l = true
  | [], _, _, _ => rfl
  | c :: l, M, nd, h => by
    obtain ⟨a, b⟩ := List.nodup_cons.mp nd
    refine and2_iff'.mpr ⟨beq_iff.mpr (bit_eq_zero.mpr (h c List.mem_cons_self)), distinct_of b fun d hd => ?_⟩
    rw [lor_eq, Nat.testBit_or, h d (List.mem_cons_of_mem _ hd), Bool.false_or]
    show (1 <<< c).testBit d = false
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [decide_eq_false_iff_not]
    rintro rfl; exact a hd

/-! ## Sum and union of bits -/

theorem lor_pow_new {S c : ℕ} (h : S.testBit c = false) : S ||| 2 ^ c = S + 2 ^ c := by
  have h0 : S / 2 ^ c % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h; omega
  obtain ⟨m, hm⟩ : ∃ m, S / 2 ^ c = 2 * m := ⟨S / 2 ^ c / 2, by omega⟩
  have hr : S % 2 ^ c < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos c)
  have e : S = 2 ^ c * (2 * m) + S % 2 ^ c := by rw [← hm]; exact (Nat.div_add_mod S (2 ^ c)).symm
  have e' : S + 2 ^ c = 2 ^ c * (2 * m + 1) + S % 2 ^ c := by rw [Nat.mul_add, Nat.mul_one]; omega
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [e', Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_or, Nat.testBit_two_pow]
  conv_lhs => rw [e, Nat.testBit_two_pow_mul_add _ hr]
  by_cases hj : j < c
  · rw [if_pos hj, if_pos hj]; have : ¬ c = j := by omega
    simp [this]
  · rw [if_neg hj, if_neg hj]
    obtain ⟨k, rfl⟩ : ∃ k, j = c + k := ⟨j - c, by omega⟩
    rw [Nat.add_sub_cancel_left]
    cases k with
    | zero => simp
    | succ k => rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * m + 1) / 2 = 2 * m / 2 by omega]; simp
theorem lor_pow_old {S c : ℕ} (h : S.testBit c = true) : S ||| 2 ^ c = S := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases e : c = i
  · subst e; simp [h]
  · simp [e]

/-- the union of `S` and the bits of `l`, and the sum -/
def orL (S : ℕ) (l : List ℕ) : ℕ := l.foldl (fun S c => S ||| 2 ^ c) S
def adL (A : ℕ) (l : List ℕ) : ℕ := l.foldl (fun A c => A + 2 ^ c) A
theorem adL_mono {A B : ℕ} (h : A ≤ B) : ∀ l : List ℕ, adL A l ≤ adL B l
  | [] => h
  | c :: l => adL_mono (A := A + 2 ^ c) (B := B + 2 ^ c) (by omega) l
theorem adL_lt {A B : ℕ} (h : A < B) : ∀ l : List ℕ, adL A l < adL B l
  | [] => h
  | c :: l => adL_lt (A := A + 2 ^ c) (B := B + 2 ^ c) (by omega) l
theorem orL_le : ∀ (l : List ℕ) (S : ℕ), orL S l ≤ adL S l
  | [], _ => le_rfl
  | c :: l, S => (orL_le l (S ||| 2 ^ c)).trans (adL_mono (by
      cases h : S.testBit c
      · rw [lor_pow_new h]
      · rw [lor_pow_old h]; exact Nat.le_add_right _ _) l)
/-- **If the sum is the union, no bit occurs twice.** -/
theorem nodup_of_sum : ∀ (l : List ℕ) (S : ℕ), orL S l = adL S l → distinct S l = true
  | [], _, _ => rfl
  | c :: l, S, h => by
    have h : orL (S ||| 2 ^ c) l = adL (S + 2 ^ c) l := h
    cases b : S.testBit c
    · refine and2_iff'.mpr ⟨beq_iff.mpr (bit_eq_zero.mpr b), ?_⟩
      show distinct (S ||| 1 <<< c) l = true
      rw [Nat.one_shiftLeft]
      exact nodup_of_sum l _ (by rw [h, lor_pow_new b])
    · exfalso
      have a := orL_le l (S ||| 2 ^ c)
      rw [h, lor_pow_old b] at a
      exact absurd a (not_le.mpr (adL_lt (show S < S + 2 ^ c from Nat.lt_add_of_pos_right (Nat.two_pow_pos c)) l))

/-! ## The triples -/

/-- the darts of a triple and of its antipode -/
def cod (n : ℕ) (t : ℕ × ℕ × ℕ) : List ℕ :=
  [64 * t.1 + t.2.1, 64 * t.2.1 + t.2.2, 64 * t.2.2 + t.1, 64 * ap n t.2.1 + ap n t.1, 64 * ap n t.1 + ap n t.2.2, 64 * ap n t.2.2 + ap n t.2.1]
/-- the triples of `F`, the last one first -/
def rev (F : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | k + 1 => ((F >>> (18 * k)) % 64, (F >>> (18 * k + 6)) % 64, (F >>> (18 * k + 12)) % 64) :: rev F k

theorem decQ_snoc : ∀ (k F : ℕ), decQ (k + 1) F = decQ k F ++ [((F >>> (18 * k)) % 64, (F >>> (18 * k + 6)) % 64, (F >>> (18 * k + 12)) % 64)]
  | 0, F => by simp only [decQ, Nat.mul_zero, Nat.zero_add, Nat.shiftRight_zero, List.nil_append]; rfl
  | k + 1, F => by
    have e := decQ_snoc k (F >>> 18)
    rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, ← Nat.shiftRight_add, show 18 + 18 * k = 18 * (k + 1) by ring, show 18 + (18 * k + 6) = 18 * (k + 1) + 6 by ring,
      show 18 + (18 * k + 12) = 18 * (k + 1) + 12 by ring] at e
    show _ :: decQ (k + 1) (F >>> 18) = _ :: (decQ k (F >>> 18) ++ _)
    rw [e]
theorem rev_perm (F : ℕ) : ∀ k, (rev F k).Perm (decQ k F)
  | 0 => List.Perm.refl _
  | k + 1 => by rw [decQ_snoc]; exact ((rev_perm F k).cons _).trans (List.perm_append_singleton _ _).symm

theorem la_eq {F a : ℕ} (ha : a < 2 ^ 64) (k j : ℕ) : la (Nat.add (Nat.shiftLeft F 64) a) k (64 + j) = (F >>> (18 * k + j)) % 64 := by
  show (F <<< 64 + a) >>> (18 * k + (64 + j)) % 64 = _
  rw [show 18 * k + (64 + j) = 64 + (18 * k + j) by ring, Nat.shiftRight_add, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow _ 64, Nat.mul_comm F, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt ha, Nat.add_zero]

theorem orL6 (S a b c d e f : ℕ) (l : List ℕ) : orL S (a :: b :: c :: d :: e :: f :: l) = orL (lor6 S (2 ^ a) (2 ^ b) (2 ^ c) (2 ^ d) (2 ^ e) (2 ^ f)) l := rfl
theorem adL6 (S a b c d e f : ℕ) (l : List ℕ) : adL S (a :: b :: c :: d :: e :: f :: l) = adL (add6 S (2 ^ a) (2 ^ b) (2 ^ c) (2 ^ d) (2 ^ e) (2 ^ f)) l := rfl
theorem bi_eq (x y : ℕ) : bi x y = 2 ^ (64 * x + y + 64) := by show 1 <<< _ = _; rw [Nat.one_shiftLeft]; rfl

theorem goodGo_ok {n F a : ℕ} (ha : a < 2 ^ 64) : ∀ (k S A : ℕ), goodGo n (Nat.add (Nat.shiftLeft F 64) a) k S A = true →
    (∀ t ∈ rev F k, t.1 < 2 * n ∧ t.2.1 < 2 * n ∧ t.2.2 < 2 * n) ∧ orL S (((rev F k).flatMap (cod n)).map (· + 64)) = adL A (((rev F k).flatMap (cod n)).map (· + 64))
  | 0, S, A, h => ⟨by simp [rev], beq_iff.mp h⟩
  | k + 1, S, A, h => by
    unfold goodGo at h
    simp only [fc] at h
    simp only [and2_iff', Nat.blt_eq] at h
    obtain ⟨hx, hy, hz, r⟩ := h
    obtain ⟨r1, r2⟩ := goodGo_ok ha k _ _ r
    have e0 := la_eq (F := F) ha k 0
    have e1 := la_eq (F := F) ha k 6
    have e2 := la_eq (F := F) ha k 12
    simp only [Nat.reduceAdd, Nat.add_zero] at e0 e1 e2
    rw [e0] at hx r2; rw [e1] at hy r2; rw [e2] at hz r2
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hx, hy, hz⟩
      · exact r1 t ht
    · simp only [rev, List.flatMap_cons, cod, List.cons_append, List.nil_append, List.map_cons]
      rw [orL6, adL6]
      simp only [bi_eq] at r2
      generalize (F >>> (18 * k)) % 64 = x at r2 ⊢
      generalize (F >>> (18 * k + 6)) % 64 = y at r2 ⊢
      generalize (F >>> (18 * k + 12)) % 64 = z at r2 ⊢
      exact r2

theorem ap_tau (h : N = n + n) {x : ℕ} (hx : x < 2 * n) : (tau h (fin N x)).val = ap n x := by
  have e : (fin N x).val = x := Nat.mod_eq_of_lt (by omega)
  rw [tau_val, e]
  unfold ap
  by_cases c : x < n
  · rw [if_pos c, show Nat.blt x n = true from (Nat.blt_eq).mpr c]; rfl
  · rw [if_neg c, show Nat.blt x n = false from by rw [← Bool.not_eq_true, Nat.blt_eq]; exact c]; rfl

theorem goodF_ok (h : N = n + n) {F a : ℕ} (ha : a < 2 ^ 64) (ok : goodF n F a = true) : distinct 0 (dcode (full h (triQ N n F))) = true := by
  unfold goodF at ok
  rw [fc] at ok
  obtain ⟨lt, d⟩ := goodGo_ok ha _ _ _ ok
  have nd := List.Nodup.of_map _ (distinct_ok (nodup_of_sum _ _ d)).1
  refine distinct_of ?_ fun c _ => Nat.zero_testBit c
  refine List.Perm.nodup ?_ nd
  have key : ∀ l : List (ℕ × ℕ × ℕ), (∀ t ∈ l, t.1 < 2 * n ∧ t.2.1 < 2 * n ∧ t.2.2 < 2 * n) →
      (l.flatMap (cod n)).Perm (dcode (full h (l.map fun t => (fin N t.1, fin N t.2.1, fin N t.2.2)))) := by
    intro l
    induction l with
    | nil => intro _; exact List.Perm.refl _
    | cons t l ih =>
      intro hl
      have q := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
      obtain ⟨a, b, c⟩ := hl t List.mem_cons_self
      have ea : (fin N t.1).val = t.1 := Nat.mod_eq_of_lt (by omega)
      have eb : (fin N t.2.1).val = t.2.1 := Nat.mod_eq_of_lt (by omega)
      have ec : (fin N t.2.2).val = t.2.2 := Nat.mod_eq_of_lt (by omega)
      unfold dcode full at q ⊢
      simp only [Tammes.Gen.dartsOf, List.map_cons, List.flatMap_cons, List.cons_append, List.flatMap_append, List.map_append, List.nil_append, mateT, cod, ap_tau h a, ap_tau h b, ap_tau h c, ea, eb, ec] at q ⊢
      refine (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
      refine (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ q))).trans ?_
      exact (List.perm_append_comm_assoc [_, _, _] _ _)
  exact ((rev_perm F _).flatMap_right _).trans (key _ fun t ht => lt t ((rev_perm F _).mem_iff.mpr ht))

/-- **All maps of the list are good.** -/
theorem goodM_ok (h : N = n + n) {M : ℕ} : ∀ {k : ℕ}, goodM n M k = true → ∀ m < k, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, ok, m, hm => by
    unfold goodM at ok
    obtain ⟨a, b⟩ := and2_iff'.mp ok
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with q | rfl
    · exact goodM_ok h b m q
    · exact goodF_ok h (Nat.mod_lt _ (by norm_num)) a

end Lines.Gen
#print axioms Lines.Gen.goodM_ok
