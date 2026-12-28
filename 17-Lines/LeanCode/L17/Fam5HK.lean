import L17.Fam5GK
import L17.ForbidHK

/-! # The family `Fam5` for the cheaper test, different slopes, Init only -/

noncomputable section
namespace L17.Fam5
/-- the tests of a block of rows -/
def tH (B : List Nat) : Bool := Gb.blkH tq mnF 5 I ds 338 B
end L17.Fam5
