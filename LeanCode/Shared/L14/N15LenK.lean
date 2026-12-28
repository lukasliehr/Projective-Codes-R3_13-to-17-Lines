module
public import Shared.L14.LenK

/-! # No 15 lines at the threshold of 14 lines: the exit of the search by the length of the edges, Init only -/

@[expose] public noncomputable section
namespace L14.N15
/-- as `L14.Gen.exits`; the edges of 15 lines have less excess -/
def exits (E : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := Lines.Gen.exitL L14.Gen.debt 5660000 2561245 E
end L14.N15
