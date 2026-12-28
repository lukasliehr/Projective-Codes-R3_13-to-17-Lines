import L14.RegDataD
import L14.LocData
import Shared.L14.Map
import Lines.CertRegion

/-! 14 lines: the region -/

noncomputable section
namespace L14.RegD
open Tammes.Loc.K Lines.LocK

/-- the corners below 90 degrees at vertices of degree 7 and more -/
def acute : List (Nat × Nat × Nat) := [(8, 0, 3), (18, 0, 8), (8, 18, 0), (23, 0, 13), (18, 13, 0), (23, 3, 0), (5, 1, 4), (4, 5, 1), (12, 1, 5), (5, 12, 1), (4, 1, 24), (22, 2, 7), (7, 22, 2), (7, 2, 11), (11, 7, 2), (11, 2, 20), (20, 11, 2), (22, 24, 2), (20, 2, 24), (21, 3, 12), (12, 21, 3), (8, 3, 21), (21, 8, 3), (12, 3, 23), (23, 12, 3), (22, 4, 24), (4, 24, 22), (5, 4, 27), (4, 27, 5), (12, 5, 21), (25, 21, 5), (25, 5, 27), (5, 27, 25), (26, 6, 9), (6, 9, 26), (9, 26, 6), (9, 6, 25), (6, 25, 9), (25, 9, 6), (9, 25, 27), (22, 17, 14), (4, 22, 14), (22, 14, 4), (9, 27, 14), (4, 14, 27), (9, 14, 17), (19, 18, 15), (18, 15, 19), (26, 19, 15), (19, 15, 26), (18, 10, 15), (8, 21, 16), (21, 16, 8), (21, 25, 16), (25, 16, 21), (25, 6, 16), (6, 16, 25), (8, 16, 10), (6, 10, 16), (7, 26, 17), (26, 17, 7), (22, 7, 17), (7, 17, 22), (26, 9, 17), (9, 17, 26), (8, 10, 18), (18, 8, 10), (19, 13, 18), (18, 19, 13), (26, 7, 19), (11, 19, 7), (11, 13, 19), (19, 11, 13), (12, 23, 20), (23, 20, 12), (20, 12, 23), (23, 11, 20), (11, 20, 23), (20, 23, 11), (23, 13, 11)]

/-- the reference with a uniform neighbourhood that contains the region -/
@[reducible] def inst : Inst := { LocData.inst with p := 4500, q := 100000, pd := 27562, Dg := [(1, 20), (15, 6), (5, 25), (19, 11), (5, 12), (19, 26)], n := 1, rows := [], corners := edgesT 0 edges, loose := [(1, 5, 12), (12, 20, 1), (5, 21, 12), (27, 25, 5), (15, 26, 19), (26, 15, 6), (19, 26, 7), (13, 19, 11)] }

/-- the bounds of an edge in units of `1 / 100000`; `none`: no upper bound -/
def bnd : List (ℤ × Option ℕ) := [(2177, none), (2177, none), (2647, none), (2647, none), (2647, none), (2177, none), (2177, none), (2651, none), (2651, none), (2177, none), (2647, some 2647), (2177, none), (2177, none), (2177, none), (2647, none), (2177, none), (2177, none), (2647, some 2647), (2177, none), (2647, some 2647), (2177, some 2176), (2647, none), (2647, none), (2647, none), (2651, none), (3601, none), (2647, none), (2647, none), (2647, none), (2647, none), (2647, none), (2647, some 2647), (2647, some 2647), (2647, some 2647), (2647, none), (2647, none), (2647, none), (-1649, some 2250), (2177, none)]
/-- the place of an edge in the state -/
def place (a b : ℕ) : ℕ := (reps edges).findIdx fun e => (e.1 % 14 == a % 14 && e.2 % 14 == b % 14) || (e.1 % 14 == b % 14 && e.2 % 14 == a % 14)
/-- **The region**: for each edge the largest allowed loss of the inner product, and the largest allowed gain if there is a bound. -/
def region : List (Rg 28) := L14.edges.map fun e => let b := bnd.getD (place e.1 e.2) (0, none); ⟨e.1, e.2, b.1, b.2.isSome, b.2.getD 0⟩

end L14.RegD
