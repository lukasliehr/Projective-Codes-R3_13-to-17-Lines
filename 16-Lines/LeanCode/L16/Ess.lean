import Lines.GeoEss
import L16.Base
import L16.T32

/-! # 16 lines: no antipodal path of three edges

If `x u` and `u y` are edges, then `y` and `τ x` are not neighbours. Labels of the vertices: 0 degree at most 5, 1 degree at least 6, 2 on the path. -/

namespace L16
open Tammes Tammes.CertK Tammes.Hull27 Lines
set_option maxRecDepth 100000

def ess : RingData := .of [-564, -600, -576] [-41089398, -43713119, -42007826] [0, 0, -40657064] [[0, 0, 0], [0, 2, 26], [0, 0, 75]] [[0, 10, 4], [0, 33, 0], [0, 0, 0]] 51

theorem essSmall : small 33 T32.rows = true := by decide +kernel
theorem essIdx : (idx 33).length = lanes 33 := by decide +kernel
theorem essGrid : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem essRows : rowsOK (tbOf 33 T32.rows) (ess.rows [0, 1] [2]) = true := by decide +kernel

variable {τ : Equiv.Perm (Fin 32)} {T : Atlas 32} {Y : Fin 32 → V} {R g : Fin 32 → Fin 32 → ℝ}

/-- **No antipodal path of three edges** -/
theorem no_path3 (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {x u y : Fin 32} (xu : T.edge x u) (uy : T.edge u y) : ¬ T.edge y (τ x) :=
  Lines.no_path3 ess (RingData.of_sym ..) c0_nonneg c0_lt_one (by unfold c0; norm_num) (rows_sound essGrid (small_sound essSmall) (tbOf_ok essIdx (small_sound essSmall)) essRows)
    (lo := 3) (hi := 15) (l0 := fun d => if d < 6 then 0 else 1) (l1 := fun _ => 2) (lam := 42007827) (m0 := 15213785) (m1 := 9461569) (E := 1128474983233) (by decide +kernel)
    (by unfold c0; norm_num) H s (fun v => ⟨H.reg.degree v, Nat.le_of_lt_succ (H.degree_lt (n := 16) rfl c0_nonneg (by unfold c0; norm_num) v)⟩) xu uy

end L16
#print axioms L16.no_path3
