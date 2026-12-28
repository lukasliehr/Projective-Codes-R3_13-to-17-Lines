import Lines.Model

/-! # The theorem for 17 lines

The best configuration is given by a table of its coordinates up to `10⁻¹¹`; `c` is its coherence. -/

namespace L17
open Tammes Lines
open scoped RealInnerProductSpace

/-- the coordinates of the best configuration, unit `10⁻¹²` -/
def table : Fin 17 → Fin 3 → ℤ := ![
      ![-90944577570, -675627546389, 731612262316], ![244310134579, -613879629970, -750642630051], ![371177997038, -926122835809, 67256133609], ![-695900492016, 628295297768, 347803858539],
      ![141674551081, 909751556304, 390231248593], ![-246793237680, 220249020673, -943707299287], ![740171793073, 654902914629, -152472584910],
      ![-495657728822, 640710170158, -586356456189], ![-620673244169, -386939146449, 681940481947], ![737247995633, 12017930769, 675515330895], ![911933564837, -65734500314, -405038453474],
      ![-296694228583, 46094829666, 953859424341], ![-299375424996, -378938257905, -875659837839], ![661052198974, 603785674797, 445480469989],
      ![-889881947939, 416901732839, -185210863308], ![216719235488, 953638709271, -208820461519], ![972792508306, 181317403387, 144217665398]]

/-- There is a configuration `X` near the table with a coherence `c` in the given interval, attained by exactly 32 pairs, and every set of 17 lines with coherence at most `c` is congruent to `X`. -/
def Lines17 : Prop := ∃ (c : ℝ) (X : Fin 17 → V), 816789630879238 / 10 ^ 15 ≤ c ∧ c ≤ 816789630879239 / 10 ^ 15 ∧ SepL c X ∧
  (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11) ∧ {p : Fin 17 × Fin 17 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 32 ∧
  ∀ Y : Fin 17 → V, SepL c Y → CongruentL Y X

end L17
