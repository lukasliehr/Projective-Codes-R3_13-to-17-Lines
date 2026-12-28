import Lines.GenText
import L17.LenK
import Lines.GenForbidK
import Lines.SrchFamK

/-! # 17 lines: one search for a family of 118 classes, Init only

Degrees 3, 4, 5, 6, 7, 8, 9, largest numbers 2, 5, 10, 15, 8, 3, 1. `Z`, `G`: rooms and numbers at the start, `TB`: the classes, 128 bits for each number (Lines/SrchFamK.lean). -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L17.Fm3
open Lines.Gen
gen_data "zPGjaGMyAVG8fqEwPGdPCS1u/HQ9BD/Dg4DAEzAQGgcVgk8DA5/HQmNTh40clAV7zeGQn/hWA7M5ia8ywhERABYYUwwOA6x3lq7vzMo/VcdTJz5/eQ8Nk1VloARVcECkRvaU/zsnBFZcBJIQEM4gAe0qGB4myMwIo8OATjKgDMygDOBkNI+cMa46Q14/evXs///L9f//9Q5z5ti5evvx/t/3/9/9/9/Xg8DKk7s+Gn3+zf75d99vT7Zghgc4OrtxJs983eaXf57UWGYIAGuzKbcCTW/ln01b0SZAmwghZsSGnwE1t5EavBLZBkVODOZcCNCkPTMIJYnQHMyYDNoZDA5Dpc4GAlmizGcAmTsBGgmsaUAtP+HIh5/HasPI+ArwwcgpGePQ6/iC/6+9f//9gxP/3/N729f/31sCC/vBi/s/z7aTLG+3/AzPvLZ1s+TOtxEC+SMjEyBYyBg8VvsnlfeTQiJoAoiNAxPs0ynHG4AS1N/7d/X5gURVE1utO7ZmBWQq2u1gaKj7hm/jN04z0oR54N+fiavgzv76+7//99hwnRFb48Nb1N/4Nv//j/+g4zYDnoRruRh38o6L9kfvpgK//EMK1EC8AHlfuFOLDhwXiJIADuyK3CnAjgy36BjcAstDOyKDCCJfsHArfQAGcASkIQ+OMaswgn4fHOqRbIljaOLmvrC+0LAyHYOGDc5gMxg6K4wCSQQ+YAWkGLKMaY3wx4fFEwXGkgBG6iDGagFWAAAA"
/-- the data of the search with the list `forb` of stars that do not occur -/
def Cl (forb : Nat) : Cls := ⟨68719476732, 17179869184, 9, 0, [3, 4, 5, 6, 7, 8, 9], forb, 0, 16, 0⟩
/-- the exits of a batch with the table `P` of `lenP` small maps -/
def ex (P lenP : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool := exitF 128 18 3 7 TB 332306998946228968225951765070086143 (Lines.Forbid.exitN P lenP L17.Gen.exits)
/-- the unit with the tokens `t` and the data `e` of the exits is finished, if the states `cs` are -/
def Un (forb M len P lenP e : Nat) (cs : List Cut) (t : List Nat) (A : Ag) : Bool := unit (Cl forb) (okT 17 68719476732 M len e cs (ex P lenP e)) t A
end L17.Fm3
end
