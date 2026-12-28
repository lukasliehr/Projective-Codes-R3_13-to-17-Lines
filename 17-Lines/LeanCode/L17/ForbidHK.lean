import Lines.ForbidHK
import L17.ForbidGK

/-! # Small forbidden maps for 17 lines: the cheaper test, different slopes, Init only -/

noncomputable section
namespace L17.Gb
open Lines.Forbid (Dg)
open Lines.Forbid.G (Tq Vr)
/-- the tests of a block of rows -/
def blkH (tq : Tq) (mnF : Vr) (bs I : Nat) (ds : List Dg) (b : Nat) (B : List Nat) : Bool := Lines.Forbid.G.Pe.blkH bk tq mnF bs L17.Fb.pr 361030000000000 1448940000000000 I ds b B
end L17.Gb
