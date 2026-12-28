module
public import Lines.GenLenK
public import Lines.GenExitK

/-! # 14 lines: the typed exits of the search, Init only -/

@[expose] public noncomputable section
namespace L14.Gen
/-- the debts: `cap` times the number of edges minus the fee in Shared/L14/SparseL.lean (millionths), 32 bits each: a complete star of degree d at d, a path with k edges from a point to its antipode at 16 + k -/
def debt : Nat := 0x111920b00ea7d2e00c368510087df62003ab048004e29ba002714dd00000000024a38f30223241601fc0f3901d4fa5c01ade57f0186d0a200ff39a600f4beff00ea445800dfc9b100b1d96e006dff39002a215a004e29ba002714dd00000000
/-- the exits of a unit with the data `E` -/
def exits (E : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := Lines.Gen.exitL debt 11229000 2561245 E
end L14.Gen
