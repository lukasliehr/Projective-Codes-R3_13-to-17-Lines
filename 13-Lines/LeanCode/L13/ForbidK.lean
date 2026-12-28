import Lines.ForbidK
import L13.LB16x16

/-! # Small forbidden maps for 13 lines: the numbers of the case, Init only -/

noncomputable section
namespace L13.Fb
def starFee (k : Nat) : Nat := bif Nat.beq k 3 then 4861026 else bif Nat.beq k 4 then 2983892 else bif Nat.beq k 5 then 1107512 else bif Nat.beq k 6 then 739496 else bif Nat.beq k 7 then 2605486 else bif Nat.beq k 8 then 4472527 else bif Nat.beq k 9 then 6339567 else bif Nat.beq k 10 then 8206607 else bif Nat.beq k 11 then 10073647 else 0
def pathFee (k : Nat) : Nat := bif Nat.beq k 3 then 3469348 else bif Nat.beq k 4 then 1052875 else 0
def pr : Rows.Sparse.Prices := ⟨11711000, 2536275, starFee, pathFee⟩
/-- the shared numbers of rows for 13 lines -/
def com (ds : List (Nat × Nat)) (e : Lines.Forbid.Com) : Bool := Lines.Forbid.comOK L13.LB16x16.L ds e
/-- the test of rows for 13 lines -/
def rows (ds : List (Nat × Nat)) (es : List Lines.Forbid.Com) (PT j : Nat) (Ws : List Nat) : Bool := Lines.Forbid.rowsOK L13.LB16x16.L pr 36624 147134 ds es PT j Ws
end L13.Fb
