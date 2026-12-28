import Lines.GenText
import L13.LenK
import Lines.GenForbidFK
import Lines.SrchFamK

/-! # 13 lines: one search for a family of 70 classes, Init only

Degrees 3, 4, 5, 6, 7, 8, 9, largest numbers 2, 4, 8, 11, 6, 2, 1. `Z`, `G`: rooms and numbers at the start, `TB`: the classes, 128 bits for each number (Lines/SrchFamK.lean). -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L13.Fm3
open Lines.Gen
gen_data "zPGjaGMyAVG8fqEwPGdPCS1u/HQ9BD/Dg4HAEDSQG+w//fDQF7PgMbmCxppKBMbye0c52jiZ2Aa8HFMcBgR8NokL/veGQK++Dg4jaSM04zQFjGQOMJ+HIz3//fm+/tBG/7//+//BZ/fGAj/8/P//hR2+B8kCy/P+fAjM8AY8/j8fgfGYkhGgn4ReG4HlSSknBOQxBIxoxBDqi//+//2//3fhzv+n//vc//dz6hz/Zv/DzffzEO/8fw5/g02Nx4hx3/Hw7HE2sGkXfo85+BcWAzq1g4wSEwcCMWATs0A7cDlPjJwQAATVwKzw4rADCAkPjMBzBqA4UNo5qbY0IOaU8/2u722/bvf9/2Wo8nSnGt6cuddvyUo8nAHC1cKnuuVIC8YCBYUFPzbBCgwIZUBH0CtIIlGNgeIS8vGSnqf3crhGiWwUgQOwzEUgxRDoGhE/7ALdwATAAAAA"
/-- the data of the search with the list `forb` of stars that do not occur -/
def Cl (forb : Nat) : Cls := ⟨268435452, 67108864, 9, 0, [3, 4, 5, 6, 7, 8, 9], forb, 0, 16, 0⟩
/-- the exits of a batch with the table `P` of `lenP` small maps -/
def ex (P lenP : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := exitF 128 14 3 7 TB 1180591620717411303423 (Lines.Forbid.exitNF P lenP L13.Gen.exits)
/-- the unit with the tokens `t` and the data `e` of the exits is finished, if the states `cs` are -/
def Un (forb M len P lenP e : Nat) (cs : List Cut) (t : List Nat) (A : Ag) : Bool := unit (Cl forb) (okT 13 268435452 M len e cs (ex P lenP e)) t A
end L13.Fm3
end
