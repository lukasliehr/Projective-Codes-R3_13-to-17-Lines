module
public import Lines.GenEndK

/-! # A fast test for the list of triangulations, Init only

`goodF n F a`: the darts of the `2 n - 2` triples of `F` and of their antipodes are different. Each dart `x y` is the bit `64 x + y + 64`; the sum `A` of the bits is equal to their union `S` only if no bit
occurs twice. The number `a < 2 ^ 64` is different for each triangulation and stays in the low 64 bits of all large numbers: the kernel finds a number again by its low 64 bits, and without `a` these are
the same for all triangulations (56 ms instead of 4 ms for each of them). -/

@[expose] public noncomputable section
namespace Lines.Gen
open Tammes.FaceK (force and2)

/-- the antipode of the label `x` -/
def ap (n x : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.sub x n) (Nat.add x n) (Nat.blt x n)
/-- the bit of the dart `x y` -/
def bi (x y : Nat) : Nat := Nat.shiftLeft 1 (Nat.add (Nat.add (Nat.mul 64 x) y) 64)
def lor6 (S a b c d e f : Nat) : Nat := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor S a) b) c) d) e) f
def add6 (S a b c d e f : Nat) : Nat := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add S a) b) c) d) e) f
/-- the label at the bit `18 k + j` -/
def la (G k j : Nat) : Nat := Nat.mod (Nat.shiftRight G (Nat.add (Nat.mul 18 k) j)) 64
def goodGo (n G k : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun S A => Nat.beq S A) (fun k ih S A =>
    force (la G k 64) fun x => force (la G k 70) fun y => force (la G k 76) fun z =>
      and2 (Nat.blt x (Nat.mul 2 n)) (and2 (Nat.blt y (Nat.mul 2 n)) (and2 (Nat.blt z (Nat.mul 2 n))
        (force (ap n x) fun x' => force (ap n y) fun y' => force (ap n z) fun z' =>
          force (lor6 S (bi x y) (bi y z) (bi z x) (bi y' x') (bi x' z') (bi z' y')) fun S' => force (add6 A (bi x y) (bi y z) (bi z x) (bi y' x') (bi x' z') (bi z' y')) fun A' => ih S' A')))) k
def goodF (n F a : Nat) : Bool := force (Nat.add (Nat.shiftLeft F 64) a) fun G => goodGo n G (Nat.sub (Nat.mul 2 n) 2) a a
/-- the maps with the numbers below `k` -/
def goodM (n M k : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun m ih => and2 (goodF n (mapF n M m) (Nat.mod (Nat.succ m) 18446744073709551616)) ih) k

end Lines.Gen
