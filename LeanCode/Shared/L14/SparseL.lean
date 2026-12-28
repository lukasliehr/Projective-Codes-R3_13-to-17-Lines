import Lines.SparseL
import Shared.L14.Budget
import Lines.Star
import Tammes.DegSat
import Tammes.DegSlow
import Shared.L14.T32

noncomputable section
namespace Rows.Sparse.N14
open Lines Tammes Hull27
open Finset
local notation "c₀" => (7806222/10000000 : ℝ)
def starFee (k : ℕ) : ℕ := if k = 3 then 4922685 else if k = 4 then 3036219 else if k = 5 then 1150691 else if k = 6 then 701309 else if k = 7 then 2575795 else if k = 8 then 4450281 else if k = 9 then 6324767 else if k = 10 then 8199417 else if k = 11 then 10074738 else 0
def pathFee (k : ℕ) : ℕ := if k = 3 then 3837519 else if k = 4 then 1340434 else 0
def pr : Prices := ⟨11229000,2561245,starFee,pathFee⟩

end Rows.Sparse.N14
