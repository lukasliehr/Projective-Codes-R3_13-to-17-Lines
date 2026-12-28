import Shared.L14.N15K
import Shared.L14.N15Len
import Shared.L14.Base
import Shared.L15.Facts
import Lines.SrchJoin

/-! # no 15 lines (search): facts for all its classes -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L14.N15
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
/-- one of the maps of `M` -/
def Goal (T : Atlas 30) : Prop := ∃ m < 6, ∃ σ, Comm L15.h30 σ ∧ Shows T σ (full L15.h30 (triQ 30 15 (mapF 15 M m)))
theorem good : ∀ m < 6, distinct 0 (dcode (full L15.h30 (triQ 30 15 (mapF 15 M m)))) = true := by decide +kernel
theorem hd : dictHead forb 16 = true := by decide +kernel
theorem bad : badAll [] Lines.Fours.cap 19 forb 16 = true := by decide +kernel
abbrev Q (C : Cls) (A : Ag) : Prop := Dn L15.h30 M 6 Goal exits C A
theorem un {C : Cls} {e : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} (u : Un C e cs t A = true) (d : DnC L15.h30 M 6 Goal exits C cs) : Q C A := Lines.Gen.un u d
/-- a class -/
theorem fin {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ} {C : Cls} {c dg q Z0 G0 d j : ℕ} {l : List ℕ} {Wl : List (List ℕ)}
    (ok : clsOk 15 C c dg q Z0 G0 l d j Wl = true) (w : DnW L15.h30 M 6 Goal exits C Z0 G0 Wl) (e : C.dict = forb) (e0 : C.B = 0)
    (H : IsHullA (tau L15.h30) T c0 Y R g) (s : Sep c0 Y) (K : L15.Known T) (k : IsClass T c dg q) : Goal T :=
  class_done ok w k H c0_nonneg (by unfold c0; norm_num) (by norm_num) (by rw [e, e0]; exact dict_bad H.toIsHull.reg K.stars (fun v => (K.hi v).trans (by norm_num)) bad) (by rw [e]; exact hd)
    (fun _ Qu => exits_sound _ H s Qu) good fun m hm σ a b => ⟨m, hm, σ, a, b⟩
end L14.N15
end
#print axioms L14.N15.fin
