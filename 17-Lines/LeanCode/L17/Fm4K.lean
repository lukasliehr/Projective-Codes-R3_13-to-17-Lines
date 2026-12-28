import Lines.GenText
import L17.LenK
import Lines.GenForbidFK
import Lines.SrchFamK

/-! # 17 lines: one search for a family of 119 classes, Init only

Degrees 4, 5, 6, 7, 8, 9, largest numbers 7, 11, 14, 9, 3, 1. `Z`, `G`: rooms and numbers at the start, `TB`: the classes, 128 bits for each number (Lines/SrchFamK.lean). -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L17.Fm4
open Lines.Gen
gen_data "tX5zrNRQUc83usSn0A6mSaQQhubylE9QlmarSAZoEaLGIepQLBq10LGsHE9QFFa30gIq/F4hSaFvYIEqg0qlQYzhkDeoQR2oeoJLahGDCRPYTFT7OO7mQJN3KERQyDew8Bmf8dnvz7t+ZC8MGoFHkWU4nZkJOuntGddNm6iB+BNDTz9JE6Qy+67N7YDto1jeeSQz8cRLOjn4y+yTqaw3/s7ceHxTB59k093VlgQnOjLx4Jg3dOLMrM54gA/DNJ665wCOtw8CobQAAkgLRgOgJCAGMAt8L82RL5lqEUpY1KaqFIE1a8jKm8DaFuOZeVNNJKHZ7kKF2KA5K5LrNH5BQkPvuyWKBIDkts2kbfLIcwLroocVSfZ9rNxXCBQwLR5h2tvsDXmfanAI6URZM8u2Xw7X5FovGYQKKY8qUGxrLIGEnCG63Owhg6cYMIY/QFjAK3O+L5/qajTu99q36oGLftB3TlyfUT2gfjPKnvicufKPlO/afDUZp8zmMX6U9UnX7pbMb8MpXsDD2st16cj7GjDblTndYuLbUm2TgDqxsWRZ5rpH1Cj4oTWuD1na0hZbUvTdyjq/ea675ENxt70c88/Xdmf9NZSJq7fgBLY6tzkKRpd+t8BSyVpMzLDtaiST31S58sS17ozjexYluBcqNd3rPGKv8o9H7JYAx7uXaFsOLEzEtslntDj+/LjEMhM+LAYwhRCNoHh2Wy/U/Hlxb3v/TDueQxbmo6eS0ZwZNM2mFRR2Hvp351XCHg1LrYbf59fo/jvg5wYWgLaaE+PA"
/-- the data of the search with the list `forb` of stars that do not occur -/
def Cl (forb : Nat) : Cls := ⟨68719476732, 17179869184, 9, 0, [4, 5, 6, 7, 8, 9], forb, 0, 16, 0⟩
/-- the exits of a batch with the table `P` of `lenP` small maps -/
def ex (P lenP : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := exitF 128 18 4 6 TB 664613997892457936451903530140172287 (Lines.Forbid.exitNF P lenP L17.Gen.exits)
/-- the unit with the tokens `t` and the data `e` of the exits is finished, if the states `cs` are -/
def Un (forb M len P lenP e : Nat) (cs : List Cut) (t : List Nat) (A : Ag) : Bool := unit (Cl forb) (okT 17 68719476732 M len e cs (ex P lenP e)) t A
end L17.Fm4
end
