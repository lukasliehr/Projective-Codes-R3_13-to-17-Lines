import L13.Fm3K
import Lines.SrchCycK

/-! # 13 lines, family 3: the units with the exits J (the surface is a sphere, Lines/SrchCycK.lean), Init only -/

noncomputable section
namespace L13.Fm3j
open Lines.Gen Fm3
/-- the unit with the tokens `t` and the data `e` of the exits is finished, if the states `cs` are; `P`: table of `lenP` small maps -/
def Un (forb M len P lenP e : Nat) (cs : List Cut) (t : List Nat) (A : Ag) : Bool := unit (Cl forb) (okT 13 268435452 M len e cs (exitJ (ex P lenP) e)) t A
end L13.Fm3j
end
