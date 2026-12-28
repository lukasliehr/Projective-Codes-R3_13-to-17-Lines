import Lines.Model

/-! # 17 lines: the threshold

The best coherence is about `.816789630879238`; all bounds are proved for coherence at most `c0`, a little more. -/

namespace L17

/-- a rational number slightly above the best coherence -/
noncomputable def c0 : ℝ := 8167897 / 10000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

end L17
