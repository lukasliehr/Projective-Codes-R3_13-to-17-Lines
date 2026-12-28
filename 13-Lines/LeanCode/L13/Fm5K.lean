import Lines.GenText
import L13.LenK
import Lines.GenForbidFK
import Lines.SrchFamK

/-! # 13 lines: one search for a family of 10 classes, Init only

Degrees 5, 6, 7, 8, 9, largest numbers 10, 7, 3, 2, 1. `Z`, `G`: rooms and numbers at the start, `TB`: the classes, 64 bits for each number (Lines/SrchFamK.lean). -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L13.Fm5
open Lines.Gen
gen_data "zPGjaGMyAVG8fqEwPGdPCS1u/HQ9hOmhfAEDk+DAxAZ+//AysZKEn6ij/zMUXMJS/Po0/BK9HgS3AzMMkCAz/UPU68hKu/Qp5GKNMvFjoRPUHAz/vNmgQPFoiLADjMAw8/rY4WELJ6/dgJAA"
/-- the data of the search with the list `forb` of stars that do not occur -/
def Cl (forb : Nat) : Cls := ⟨268435452, 67108864, 9, 0, [5, 6, 7, 8, 9], forb, 0, 16, 0⟩
/-- the exits of a batch with the table `P` of `lenP` small maps -/
def ex (P lenP : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := exitF 64 14 5 5 TB 1023 (Lines.Forbid.exitNF P lenP L13.Gen.exits)
/-- the unit with the tokens `t` and the data `e` of the exits is finished, if the states `cs` are -/
def Un (forb M len P lenP e : Nat) (cs : List Cut) (t : List Nat) (A : Ag) : Bool := unit (Cl forb) (okT 13 268435452 M len e cs (ex P lenP e)) t A
end L13.Fm5
end
