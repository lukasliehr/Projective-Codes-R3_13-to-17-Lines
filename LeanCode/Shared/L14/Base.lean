import Lines.Model

/-! # 14 lines: the threshold

The best coherence is about `.7806221927852336`; all bounds are proved for coherence at most `c0`, a little more. -/

namespace L14

/-- a rational number slightly above the best coherence -/
noncomputable def c0 : ℝ := 7806222 / 10000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

end L14
