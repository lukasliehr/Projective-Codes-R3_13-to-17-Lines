import Lines.GenText
import L17.LenK
import Lines.GenForbidFK
import Lines.SrchFamK

/-! # 17 lines: one search for a family of 21 classes, Init only

Degrees 5, 6, 7, 8, 9, largest numbers 13, 11, 5, 3, 1. `Z`, `G`: rooms and numbers at the start, `TB`: the classes, 64 bits for each number (Lines/SrchFamK.lean). -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L17.Fm5
open Lines.Gen
gen_data "zPGjaGMyAVG8fqEwPGdPCS1u/HQ9hOmhDAE/h//fgU/HI1//DIzmpQcqLO+//lHqLm0o/HU6fBl+T/GC9HqWaI0VwJYaDCASgrAMM4EAz/ceo09/e5gQ3PU62ZDMN/tzCE6WgoP+hwlBehaOsClmR0oHsDg5/LZfQoTwGxhQbgIQohGz5ADDPBw8/74hcDJdqjQS3KwwVPMO8/NJFAAA"
/-- the data of the search with the list `forb` of stars that do not occur -/
def Cl (forb : Nat) : Cls := ⟨68719476732, 17179869184, 9, 0, [5, 6, 7, 8, 9], forb, 0, 16, 0⟩
/-- the exits of a batch with the table `P` of `lenP` small maps -/
def ex (P lenP : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := exitF 64 18 5 5 TB 2097151 (Lines.Forbid.exitNF P lenP L17.Gen.exits)
/-- the unit with the tokens `t` and the data `e` of the exits is finished, if the states `cs` are -/
def Un (forb M len P lenP e : Nat) (cs : List Cut) (t : List Nat) (A : Ag) : Bool := unit (Cl forb) (okT 17 68719476732 M len e cs (ex P lenP e)) t A
end L17.Fm5
end
