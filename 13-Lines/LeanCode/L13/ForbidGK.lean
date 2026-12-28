import Lines.ForbidGK
import L13.ForbidFK

/-! # Small forbidden maps for 13 lines: the cheaper test, Init only -/

noncomputable section
namespace L13.Gb
open Lines.Forbid (Dg)
open Lines.Forbid.G (Tq Vr)
/-- the block of the table with one more lane -/
def bk : Tammes.CertK.Blk.Bk := Lines.Forbid.G.blT L13.Fb.bk
theorem tp : Lines.Forbid.G.tpOK L13.Fb.bk = true := by decide +kernel
/-- the tests of a block of rows -/
def blkG (tq : Tq) (mnF : Vr) (bs I : Nat) (ds : List Dg) (b : Nat) (B : List Nat) : Bool := Lines.Forbid.G.blkG bk tq mnF bs L13.Fb.pr 366240000000000 1471340000000000 I ds b B
end L13.Gb
