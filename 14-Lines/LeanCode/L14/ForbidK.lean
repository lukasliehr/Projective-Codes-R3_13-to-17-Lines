import Lines.ForbidK
import Shared.L14.LB16x16

/-! # Small forbidden maps for 14 lines: the numbers of the case, Init only -/

noncomputable section
namespace L14.Fb
def starFee (k : Nat) : Nat := bif Nat.beq k 3 then 4922685 else bif Nat.beq k 4 then 3036219 else bif Nat.beq k 5 then 1150691 else bif Nat.beq k 6 then 701309 else bif Nat.beq k 7 then 2575795 else bif Nat.beq k 8 then 4450281 else bif Nat.beq k 9 then 6324767 else bif Nat.beq k 10 then 8199417 else bif Nat.beq k 11 then 10074738 else 0
def pathFee (k : Nat) : Nat := bif Nat.beq k 3 then 3837519 else bif Nat.beq k 4 then 1340434 else 0
def pr : Rows.Sparse.Prices := ⟨11229000, 2561245, starFee, pathFee⟩
/-- the shared numbers of rows for 14 lines -/
def com (ds : List (Nat × Nat)) (e : Lines.Forbid.Com) : Bool := Lines.Forbid.comOK L14.LB16x16.L ds e
/-- the test of rows for 14 lines -/
def rows (ds : List (Nat × Nat)) (es : List Lines.Forbid.Com) (PT j : Nat) (Ws : List Nat) : Bool := Lines.Forbid.rowsOK L14.LB16x16.L pr 36489 146550 ds es PT j Ws
end L14.Fb
