import Lines.Model

/-! # The theorem for 14 lines

The best configuration is given by a table of its coordinates up to `10⁻¹¹`; `c` is its coherence. -/

namespace L14
open Tammes Lines
open scoped RealInnerProductSpace

/-- the coordinates of the best configuration, unit `10⁻¹²` -/
def table : Fin 14 → Fin 3 → ℤ := ![
      ![-617988284571, -464883723535, -634013882912], ![-186440862588, -463233748707, 866403081029], ![744072179751, -660003835088, 103689579949],
      ![-921651762741, -384675150218, -50823784212], ![275629047122, 1791757004, 961262408497], ![-546286091292, 91852547296, 832547065346], ![-53760026640, 952182614438, -300762577955],
      ![936601319641, -174582147686, -303807573565], ![-872943410550, 124518776584, -471661824038], ![362232053321, 907480086271, 212762385230],
      ![-440712543166, 578007798857, -686789224403], ![292158717521, -902911505057, -315268294969], ![-565454441492, -726183331316, 391048646483],
      ![69674505756, -551846796126, -831029829100]]

/-- There is a configuration `X` near the table with a coherence `c` in the given interval, attained by exactly 26 pairs, and every set of 14 lines with coherence at most `c` is congruent to `X`. -/
def Lines14 : Prop := ∃ (c : ℝ) (X : Fin 14 → V), 780622192785236 / 10 ^ 15 ≤ c ∧ c ≤ 780622192785237 / 10 ^ 15 ∧ SepL c X ∧
  (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11) ∧ {p : Fin 14 × Fin 14 | p.1 < p.2 ∧ |⟪X p.1, X p.2⟫| = c}.ncard = 26 ∧
  ∀ Y : Fin 14 → V, SepL c Y → CongruentL Y X

end L14
