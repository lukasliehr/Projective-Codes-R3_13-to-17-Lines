import L17.RegData0
import L17.LocData0
import L17.Map0
import Lines.CertRegion

/-! 17 lines: the region -/

noncomputable section
namespace L17.Reg0
open Tammes.Loc.K Lines.LocK

/-- the corners below 90 degrees at vertices of degree 7 and more -/
def acute : List (Nat × Nat × Nat) := [(0, 2, 24), (2, 24, 0), (0, 11, 8), (11, 8, 0), (11, 0, 22), (0, 22, 11), (0, 24, 22), (2, 0, 32), (0, 32, 2), (1, 2, 21), (2, 21, 1), (1, 10, 20), (10, 20, 1), (28, 1, 12), (1, 12, 28), (12, 28, 1), (2, 1, 20), (1, 20, 2), (12, 1, 21), (21, 12, 1), (10, 1, 28), (1, 28, 10), (31, 2, 20), (2, 20, 31), (2, 31, 24), (31, 24, 2), (21, 2, 32), (2, 32, 21), (27, 3, 14), (14, 27, 3), (4, 6, 15), (6, 15, 4), (6, 4, 13), (4, 13, 6), (4, 29, 13), (29, 13, 4), (26, 5, 12), (12, 26, 5), (26, 7, 5), (12, 5, 28), (28, 12, 5), (6, 10, 25), (10, 25, 6), (6, 13, 16), (10, 6, 16), (6, 16, 10), (26, 14, 7), (27, 8, 11), (11, 27, 8), (29, 9, 13), (9, 13, 29), (9, 16, 13), (9, 31, 16), (31, 16, 9), (31, 10, 16), (10, 16, 31), (19, 17, 7), (17, 7, 19), (28, 17, 25), (17, 25, 28), (28, 5, 17), (17, 28, 5), (17, 5, 7), (19, 15, 17), (17, 19, 15), (19, 18, 4), (18, 4, 19), (27, 18, 3), (18, 3, 27), (11, 29, 18), (29, 18, 11), (18, 11, 29), (19, 3, 18), (18, 19, 3), (29, 4, 18), (4, 18, 29), (27, 11, 18), (18, 27, 11), (14, 3, 19), (19, 14, 3), (14, 19, 7), (19, 7, 14), (4, 15, 19), (19, 4, 15), (10, 31, 20), (31, 20, 10), (23, 21, 32), (21, 32, 23), (23, 30, 21), (21, 23, 30), (12, 21, 30), (21, 30, 12), (9, 29, 22), (29, 22, 9), (9, 22, 24), (29, 11, 22), (11, 22, 29), (27, 23, 8), (23, 8, 27), (23, 33, 30), (27, 33, 23), (23, 27, 33), (9, 24, 31), (10, 28, 25), (28, 25, 10), (12, 30, 26), (26, 12, 30), (26, 30, 33), (14, 26, 33), (26, 33, 14), (14, 33, 27), (27, 14, 33)]

/-- the reference with a uniform neighbourhood that contains the region -/
@[reducible] def inst : Inst := { LocData0.inst with p := 8010, q := 100000, pd := 8010, Dg := [], n := 1, rows := [], corners := edgesT 0 edges, loose := [(21, 1, 2), (20, 1, 10), (4, 19, 18), (3, 27, 18)] }

/-- the bounds of an edge in units of `1 / 100000`; `none`: no upper bound -/
def bnd : List (ℤ × Option ℕ) := [(3441, some 4300), (3893, none), (3893, none), (3893, none), (3893, some 3893), (3446, none), (3447, some 3444), (3446, none), (3893, none), (3892, some 3894), (3886, none), (3893, none), (3446, none), (7501, some 3905), (3893, none), (3440, some 3440), (3893, none), (3886, none), (3886, none), (3441, some 4300), (3886, some 3886), (3886, none), (3893, none), (3893, none), (3893, none), (3446, none), (3893, none), (3893, none), (3893, some 3893), (3893, none), (3886, none), (3886, none), (3891, none), (3886, none), (3893, none), (3893, none), (3892, some 3894), (3001, none), (5201, none), (3891, none), (3893, none), (3901, some 8002), (3886, some 3886), (3446, none), (3886, some 3886), (3893, none), (3893, none), (3893, none)]
/-- the place of an edge in the state -/
def place (a b : ℕ) : ℕ := (reps edges).findIdx fun e => (e.1 % 17 == a % 17 && e.2 % 17 == b % 17) || (e.1 % 17 == b % 17 && e.2 % 17 == a % 17)
/-- **The region**: for each edge the largest allowed loss of the inner product, and the largest allowed gain if there is a bound. -/
def region : List (Rg 34) := L17.V0.edges.map fun e => let b := bnd.getD (place e.1 e.2) (0, none); ⟨e.1, e.2, b.1, b.2.isSome, b.2.getD 0⟩

end L17.Reg0
