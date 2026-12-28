module

public import L17.None18D

/-! # No 18 lines at the threshold of 17 lines: the evaluation, Init only -/

@[expose] public section
namespace L17
open Lines

theorem check18 : TriK.check None18.data.dec = true := by decide +kernel

end L17
