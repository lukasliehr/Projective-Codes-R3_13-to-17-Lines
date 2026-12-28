import L17.Fam4GK
import L17.ForbidHK

/-! # The family `Fam4` for the cheaper test, different slopes, Init only -/

noncomputable section
namespace L17.Fam4
/-- the tests of a block of rows -/
def tH (B : List Nat) : Bool := Gb.blkH tq mnF 4 I ds 394 B
end L17.Fam4
