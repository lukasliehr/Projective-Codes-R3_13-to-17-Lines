module
public import Lines.GenLenK
public import Lines.GenExitK

/-! # 13 lines: the typed exits of the search, Init only -/

@[expose] public noncomputable section
namespace L13.Gen
/-- the debts: `cap` times the number of edges minus the fee in L13/SparseL.lean (millionths), 32 bits each: a complete star of degree d at d, a path with k edges from a point to its antipode at 16 + k -/
def debt : Nat := 0x10ee74500e833f200c1809f008abc81003f29d5004d66a60026b35300000000024481dd021dce8a01f71b3701d067e401a9b4910183013e00fb91fc00f15bc900e7259700dceb4a00b09a67006d45780029ed97004d66a60026b35300000000
/-- the exits of a unit with the data `E` -/
def exits (E : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := Lines.Gen.exitL debt 11711000 2536275 E
end L13.Gen
