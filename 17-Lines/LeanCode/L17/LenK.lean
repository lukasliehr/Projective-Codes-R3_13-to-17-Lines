module
public import Lines.GenLenK
public import Lines.GenExitK

/-! # 17 lines: the typed exits of the search, Init only -/

@[expose] public noncomputable section
namespace L17.Gen
/-- the debts: `cap` times the number of edges minus the fee in L17/SparseL.lean (millionths), 32 bits each: a complete star of degree d at d, a path with k edges from a point to its antipode at 16 + k -/
def debt : Nat := 0x1194bf400f11c8800c5b07f007c33700029675400505ed800282f6c00000000025ac754023297e8020a687c01e2391001ba09a40191da380109d98600fe9b9600f35d3400e81ed100b573f4007017e8002ab5d400505ed800282f6c00000000
/-- the exits of a unit with the data `E` -/
def exits (E : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := Lines.Gen.exitL debt 13103000 2633580 E
end L17.Gen
