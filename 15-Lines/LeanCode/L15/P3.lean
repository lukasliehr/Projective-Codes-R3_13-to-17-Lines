import L15.P3T0
import L15.P3T1
import L15.P3T2
import L15.P3T3
import L15.P3T4
import L15.P3T5
import L15.P3T6
import L15.P3T7
import L15.P3T8

/-! # 15 lines: no antipodal path of three edges, class by class

`no_path3`: in a class of degrees that passes the test `P3K.test degs cuts` (`decide +kernel`) there are no edges `x a`, `a b`, `b (τ x)`. -/

namespace L15.P3
open Tammes Tammes.Hull27 Lines
def cuts : List P3K.Cut := [P3T0.cut, P3T1.cut, P3T2.cut, P3T3.cut, P3T4.cut, P3T5.cut, P3T6.cut, P3T7.cut, P3T8.cut]
def degs : List Nat := [4, 5, 6, 7, 8]

theorem cuts_ok (τ : Equiv.Perm (Fin 30)) : ∀ k ∈ cuts, P3K.Valid τ c0 degs k := by
  intro k hk
  simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P3T0.valid τ
  · exact P3T1.valid τ
  · exact P3T2.valid τ
  · exact P3T3.valid τ
  · exact P3T4.valid τ
  · exact P3T5.valid τ
  · exact P3T6.valid τ
  · exact P3T7.valid τ
  · exact P3T8.valid τ

/-- **No antipodal path of three edges** -/
theorem no_path3 {τ : Equiv.Perm (Fin 30)} {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ} {c dg q : ℕ} (ok : P3K.test degs cuts c dg q = true) (cl : Price.IsClass T c dg q)
    (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) : ∀ x a b, T.edge x a → T.edge a b → ¬ T.edge b (τ x) :=
  P3K.p3_test c0_nonneg (by unfold c0; norm_num) (cuts_ok τ) ok cl H s

end L15.P3
#print axioms L15.P3.no_path3
