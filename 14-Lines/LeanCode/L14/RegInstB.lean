import L14.RegDataB
import L14.LocData
import Shared.L14.Map
import Lines.CertRegion

/-! 14 lines: the region -/

noncomputable section
namespace L14.RegB
open Tammes.Loc.K Lines.LocK

/-- the corners below 90 degrees at vertices of degree 7 and more -/
def acute : List (Nat × Nat × Nat) := []

/-- the reference with a uniform neighbourhood that contains the region -/
@[reducible] def inst : Inst := { LocData.inst with p := 4499, q := 100000, pd := 27562, Dg := [(5, 25), (19, 11)], n := 1, rows := [], corners := edgesT 0 edges, loose := [(27, 25, 5), (13, 19, 11)] }

/-- the bounds of an edge in units of `1 / 100000`; `none`: no upper bound -/
def bnd : List (ℤ × Option ℕ) := [(2177, none), (2177, none), (2647, none), (2647, none), (2647, none), (2177, none), (2177, none), (2177, some 2176), (2177, none), (2177, none), (2647, some 2647), (2177, none), (2177, none), (2177, none), (2647, none), (2177, none), (2177, none), (2647, some 2647), (2177, none), (2647, some 2647), (2177, some 2176), (2647, none), (2647, none), (2647, none), (2651, none), (4499, some 2647), (2647, none), (2647, none), (2647, none), (2647, none), (2647, none), (2647, some 2647), (2647, some 2647), (2647, some 2647), (2647, none), (2647, none), (2647, none), (2181, some 1800), (2177, none)]
/-- the place of an edge in the state -/
def place (a b : ℕ) : ℕ := (reps edges).findIdx fun e => (e.1 % 14 == a % 14 && e.2 % 14 == b % 14) || (e.1 % 14 == b % 14 && e.2 % 14 == a % 14)
/-- **The region**: for each edge the largest allowed loss of the inner product, and the largest allowed gain if there is a bound. -/
def region : List (Rg 28) := L14.edges.map fun e => let b := bnd.getD (place e.1 e.2) (0, none); ⟨e.1, e.2, b.1.toNat, b.2.isSome, b.2.getD 0⟩

end L14.RegB
