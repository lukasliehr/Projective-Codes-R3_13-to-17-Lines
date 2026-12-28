import Lines.SrchStar

/-! # The dictionaries of several batches below the same star number

`badM`: the test `badE` for all dictionaries of the list `L`, the set of the rotations of the first `i` stars is computed once. -/

noncomputable section
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price
/-- the entries of one dictionary; `B`: the rotations of the finished stars, one bit each -/
def badF (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (low r : ℕ) (ds : List ℕ) (B : ℕ) (q : ℕ × ℕ) : Bool :=
  q.1 >>> (64 * q.2) == 0 && (List.range q.2).all fun e => Tammes.FaceK.force (q.1 >>> (64 * e) % 2 ^ 40) fun key =>
    (key / 16 ^ r == r && allW ds (fun w => (B >>> val w) % 2 == 1 || Word.bad tips cap low (enc w)) [] (wordOf r key)) || Word.bad tips cap low key
def badM (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (low r : ℕ) (ds : List ℕ) (Ws : List (List ℕ)) (i : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  ds.all (· < 16) && ((Ws.take i).all (fun W => W.length == r && W.all (· < 16)) && Tammes.FaceK.force (bitsK (clos Ws i)) fun B => L.all (badF tips cap low r ds B))
theorem badM_ok {tips : List (ℕ × ℕ × ℕ)} {cap : ℕ → ℕ} {low r i : ℕ} {ds : List ℕ} {Ws : List (List ℕ)} {L : List (ℕ × ℕ)} (h : badM tips cap low r ds Ws i L = true) : ∀ q ∈ L, badE tips cap low q.1 q.2 r ds Ws i = true := fun q hq => by
  unfold badM at h
  unfold badE
  simp only [forceB, Bool.and_eq_true] at h ⊢
  have := List.all_eq_true.mp h.2.2 q hq
  unfold badF at this
  rw [Bool.and_eq_true] at this
  exact ⟨this.1, h.1, h.2.1, this.2⟩
end Lines.Gen
end
#print axioms Lines.Gen.badM_ok
