module
public import L13.LenK

/-! # No 14 lines at the threshold of 13 lines: the exit of the search by the length of the edges, Init only -/

@[expose] public noncomputable section
namespace L13.N14
/-- as `L13.Gen.exits`; the edges of 14 lines have less excess -/
def exits (E : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := Lines.Gen.exitL L13.Gen.debt 6194000 2536275 E
end L13.N14
