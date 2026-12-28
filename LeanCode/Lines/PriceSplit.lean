import Lines.Price
import Lines.GenEndK

/-! # The check of a price dictionary in parts

`dictOK` for a dictionary with many thousand entries needs too much memory in one evaluation: `dicPart` checks the entries `lo, …, lo + k - 1`. -/

noncomputable section
namespace Lines.Price
open Tammes.FaceK (force and2)

/-- the entries `lo … lo + k - 1` of a price dictionary -/
def dicPart (den F : Nat) (V p2 : List Int) (c dg q dict lo k : Nat) : Bool :=
  Tammes.FaceK.all k fun i => force (ent dict (Nat.add lo i)) fun e => entP den F V p2 c dg q (Nat.mod e 1099511627776) (Nat.shiftRight e 40)

variable {den F : ℕ} {V p2 : List ℤ} {c dg q dict lo k m len : ℕ}

theorem all_iff₀ {n : ℕ} {f : ℕ → Bool} : Tammes.FaceK.all n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [Tammes.FaceK.all]
  | succ n ih =>
    have : Tammes.FaceK.all (n + 1) f = and2 (f n) (Tammes.FaceK.all n f) := rfl
    rw [this, Nat.forall_lt_succ_right, ← ih]
    cases f n <;> cases Tammes.FaceK.all n f <;> simp [and2]

theorem dicPart.add (a : dicPart den F V p2 c dg q dict lo k = true) (b : dicPart den F V p2 c dg q dict (lo + k) m = true) : dicPart den F V p2 c dg q dict lo (k + m) = true := by
  unfold dicPart at *
  rw [all_iff₀] at *
  intro i hi
  by_cases h : i < k
  · exact a i h
  · have := b (i - k) (by omega)
    rwa [show Nat.add (lo + k) (i - k) = Nat.add lo i from by show lo + k + (i - k) = lo + i; omega] at this
theorem dicPart.all (a : dicPart den F V p2 c dg q dict 0 len = true) (h : Nat.beq (Nat.shiftRight dict (Nat.mul 64 len)) 0 = true) : dictOK den F V p2 c dg q dict len = true := by
  unfold dicPart at a; unfold dictOK
  rw [all_iff₀] at a
  have : Tammes.FaceK.all len (fun i => force (ent dict i) fun e => entP den F V p2 c dg q (Nat.mod e 1099511627776) (Nat.shiftRight e 40)) = true :=
    all_iff₀.mpr fun i hi => by have := a i hi; rwa [show Nat.add 0 i = i from Nat.zero_add i] at this
  rw [this, h]; rfl
attribute [irreducible] dicPart
end Lines.Price

namespace Lines.Gen
/-- the maps number `m, m + 1, …` of `M` are the elements of the list -/
def mapsEq (n M : Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) fun F _ ih m => Tammes.FaceK.and2 (Nat.beq (mapF n M m) F) (Tammes.FaceK.force (Nat.add m 1) ih)

theorem mapsEq_ok {n M : ℕ} {l : List ℕ} : ∀ {m : ℕ}, mapsEq n M l m = true → ∀ i < l.length, mapF n M (m + i) ∈ l := by
  induction l with
  | nil => intro m _ i hi; simp at hi
  | cons F l ih =>
    intro m h i hi
    have h' : Tammes.FaceK.and2 (Nat.beq (mapF n M m) F) (mapsEq n M l (m + 1)) = true := h
    have h2 : Nat.beq (mapF n M m) F = true ∧ mapsEq n M l (m + 1) = true := by
      revert h'; cases Nat.beq (mapF n M m) F <;> cases mapsEq n M l (m + 1) <;> simp [Tammes.FaceK.and2]
    match i with
    | 0 => rw [Nat.add_zero, Nat.eq_of_beq_eq_true h2.1]; exact List.mem_cons_self ..
    | i + 1 =>
      rw [show m + (i + 1) = m + 1 + i by omega]
      exact List.mem_cons_of_mem _ (ih h2.2 i (by simpa using hi))
/-- the maps `m, …, m + k - 1` of `M` are the elements `a, …, a + k - 1` of `L` -/
theorem maps_mem {n M m a k : ℕ} {L : List ℕ} (h : mapsEq n M ((L.drop a).take k) m = true) (e : ((L.drop a).take k).length = k) : ∀ i < k, mapF n M (m + i) ∈ L := fun i hi =>
  List.mem_of_mem_drop (List.mem_of_mem_take (mapsEq_ok h i (by rw [e]; exact hi)))
end Lines.Gen
