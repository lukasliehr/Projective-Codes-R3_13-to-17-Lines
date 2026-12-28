import L13.N14K
import L13.N14Len
import L13.Base
import Shared.L14.Facts
import Lines.SrchJoin

/-! # no 14 lines (search): facts for all its classes -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L13.N14
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
/-- one of the maps of `M` -/
def Goal (T : Atlas 28) : Prop := ∃ m < 7, ∃ σ, Comm L14.h28 σ ∧ Shows T σ (full L14.h28 (triQ 28 14 (mapF 14 M m)))
theorem good : ∀ m < 7, distinct 0 (dcode (full L14.h28 (triQ 28 14 (mapF 14 M m)))) = true := by decide +kernel
theorem hd : dictHead forb 25 = true := by decide +kernel
theorem bad : badAll L14.tips Lines.Fours.cap 19 forb 25 = true := by decide +kernel
abbrev Q (C : Cls) (A : Ag) : Prop := Dn L14.h28 M 7 Goal exits C A
theorem un {C : Cls} {e : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} (u : Un C e cs t A = true) (d : DnC L14.h28 M 7 Goal exits C cs) : Q C A := Lines.Gen.un u d
/-- a class -/
theorem fin {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ} {C : Cls} {c dg q Z0 G0 d j : ℕ} {l : List ℕ} {Wl : List (List ℕ)}
    (ok : clsOk 14 C c dg q Z0 G0 l d j Wl = true) (w : DnW L14.h28 M 7 Goal exits C Z0 G0 Wl) (e : C.dict = forb) (e0 : C.B = 0)
    (H : IsHullA (tau L14.h28) T c0 Y R g) (s : Sep c0 Y) (K : L14.Known T) (k : IsClass T c dg q) : Goal T :=
  class_done ok w k H c0_nonneg (by unfold c0; norm_num) (by norm_num) (by rw [e, e0]; exact dict_bad H.toIsHull.reg K.stars (fun v => (K.hi v).trans (by norm_num)) bad) (by rw [e]; exact hd)
    (fun _ Qu => exits_sound _ H s Qu) good fun m hm σ a b => ⟨m, hm, σ, a, b⟩
end L13.N14
end
#print axioms L13.N14.fin
