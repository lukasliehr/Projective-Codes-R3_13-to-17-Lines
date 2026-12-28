import Lines.ForbidK
import L17.LBc16x16

/-! # Small forbidden maps for 17 lines: the numbers of the case, Init only -/

noncomputable section
namespace L17.Fb
def starFee (k : Nat) : Nat := bif Nat.beq k 3 then 5101680 else bif Nat.beq k 4 then 3188168 else bif Nat.beq k 5 then 1276200 else bif Nat.beq k 6 then 589239 else bif Nat.beq k 7 then 2485952 else bif Nat.beq k 8 then 4382666 else bif Nat.beq k 9 then 6279494 else bif Nat.beq k 10 then 8177129 else bif Nat.beq k 11 then 10074765 else 0
def pathFee (k : Nat) : Nat := bif Nat.beq k 3 then 5187312 else bif Nat.beq k 4 then 2394688 else bif Nat.beq k 5 then 212125 else 0
def pr : Rows.Sparse.Prices := ⟨13103000, 2633580, starFee, pathFee⟩
/-- the shared numbers of rows for 17 lines -/
def com (ds : List (Nat × Nat)) (e : Lines.Forbid.Com) : Bool := Lines.Forbid.comOK L17.LBc16x16.L ds e
/-- the test of rows for 17 lines -/
def rows (ds : List (Nat × Nat)) (es : List Lines.Forbid.Com) (PT j : Nat) (Ws : List Nat) : Bool := Lines.Forbid.rowsOK L17.LBc16x16.L pr 36103 144894 ds es PT j Ws
end L17.Fb
