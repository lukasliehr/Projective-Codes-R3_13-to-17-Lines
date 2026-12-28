import L15.GenL
import Shared.L15.Facts
import L15.Rest
import L15.P3
import Lines.CertPairEnd
import Lines.GenAny
import Lines.PriceSplit

/-! # 15 lines: the maps that the search leaves -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L15.Gen
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
variable {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ}

/-- the maps that are left -/
def maps : List ℕ := GenL.win :: GenL.left
abbrev Goal (T : Atlas 30) : Prop := ∃ F ∈ maps, ∃ σ, Comm h30 σ ∧ Shows T σ (full h30 (triQ 30 15 F))
/-- prices, and stars that do not occur because of `Known` -/
theorem dictA {τ : Equiv.Perm (Fin 30)} {dict F A B len lenF : ℕ} (H : IsHullA τ T c0 Y R g) (K : Known T) (P : DictP τ T dict B) (hd : dict < 2 ^ (64 * len))
    (hF : badAll [] Lines.Fours.cap 19 F lenF = true) (e : dict + F * 2 ^ (64 * len) = A) : DictP τ T A B :=
  e ▸ DictP.join H.toIsHull.reg K.stars (fun v => (K.hi v).trans (by norm_num)) P hd hF
end L15.Gen
end
