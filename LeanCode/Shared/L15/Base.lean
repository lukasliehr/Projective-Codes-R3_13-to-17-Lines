import Lines.Model

/-! # 15 lines: the threshold

The best coherence is about `.786558571135581`; all bounds are proved for coherence at most `c0`, a little more. -/

namespace L15

/-- a rational number slightly above the best coherence -/
noncomputable def c0 : ℝ := 7865586 / 10000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

end L15
