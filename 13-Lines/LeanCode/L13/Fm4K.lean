import Lines.GenText
import L13.LenK
import Lines.GenForbidFK
import Lines.SrchFamK

/-! # 13 lines: one search for a family of 64 classes, Init only

Degrees 4, 5, 6, 7, 8, 9, largest numbers 6, 9, 10, 6, 2, 1. `Z`, `G`: rooms and numbers at the start, `TB`: the classes, 64 bits for each number (Lines/SrchFamK.lean). -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L13.Fm4
open Lines.Gen
gen_data "zPGjaGMyAVG8fqEwPGdPCS1u/HQ9hMuBgYG+DQ8PgwGI1//DIzmpQcqPuQ3GZ4DQphYQ/Hm3BiZ/Ao0M8AGGmAQyr/3//H5nPQ6f+/HIvE//9//h/nB5Z4/n//M+fGkgh/x//Z8DAV/f4/HM2AQ6PwfDgT10A/QNIOGa7/r/71//8//3Lv+vV+/8//Pz98/Q6/jv//E28/Ds9Peu/DYh7Pwy9YY+HgBm3ADzjBpbgBGNgBxYQYGYgRBYgNGYCoBJAYSQAmGK6/3Wu3O3fnb9/fKOOTN2cqV/7JwQnKYoKa/7GAGxKoCa+TGA7FZclQ1mGD3S/rR3bKwndq7dNG4SBGPSDThFGGhAg5/dgFXagDBAAAAA"
/-- the data of the search with the list `forb` of stars that do not occur -/
def Cl (forb : Nat) : Cls := ⟨268435452, 67108864, 9, 0, [4, 5, 6, 7, 8, 9], forb, 0, 16, 0⟩
/-- the exits of a batch with the table `P` of `lenP` small maps -/
def ex (P lenP : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := exitF 64 14 4 6 TB 18446744073709551615 (Lines.Forbid.exitNF P lenP L13.Gen.exits)
/-- the unit with the tokens `t` and the data `e` of the exits is finished, if the states `cs` are -/
def Un (forb M len P lenP e : Nat) (cs : List Cut) (t : List Nat) (A : Ag) : Bool := unit (Cl forb) (okT 13 268435452 M len e cs (ex P lenP e)) t A
end L13.Fm4
end
