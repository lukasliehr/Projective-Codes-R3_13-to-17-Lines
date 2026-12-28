import L14.SrFK
import L14.Len
import Shared.L14.Facts
import Lines.SrchFit
import Lines.SrchMap

/-! # 14 lines, search, part 6: facts for all its classes -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L14.SrF
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
/-- one of the maps of `M` -/
def Goal (T : Atlas 28) : Prop := ∃ m < 2498, ∃ σ, Comm h28 σ ∧ Shows T σ (full h28 (triQ 28 14 (mapF 14 M m)))
theorem good : ∀ m < 2498, distinct 0 (dcode (full h28 (triQ 28 14 (mapF 14 M m)))) = true := goodM_ok h28 (k := 2498) (by decide +kernel)
theorem hd : dictHead forb 71 = true := by decide +kernel
theorem bad : badAll tips Lines.Fours.cap 19 forb 71 = true := by decide +kernel
abbrev Q (C : Cls) (A : Ag) : Prop := Dn h28 M 2498 Goal (exitC 15 4 6 FB 1152921504606846975 L14.Gen.exits) C A
theorem un {C : Cls} {e : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} (u : Un C e cs t A = true) (d : DnC h28 M 2498 Goal (exitC 15 4 6 FB 1152921504606846975 L14.Gen.exits) C cs) : Q C A := Lines.Gen.un u d
/-- a class -/
theorem fin {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ} {C : Cls} {c dg q Z0 G0 d j : ℕ} {l : List ℕ} {Wl : List (List ℕ)}
    (ok : clsOk 14 C c dg q Z0 G0 l d j Wl = true) (i : ℕ) (fk : fitOK 15 4 6 FB 1152921504606846975 i l = true) (w : DnW h28 M 2498 Goal (exitC 15 4 6 FB 1152921504606846975 L14.Gen.exits) C Z0 G0 Wl) (e : C.dict = forb) (e0 : C.B = 0)
    (H : IsHullA (tau h28) T c0 Y R g) (s : Sep c0 Y) (K : Known T) (k : IsClass T c dg q) : Goal T :=
  class_fam ok fk w k H c0_nonneg c0_two (by norm_num) (by rw [e, e0]; exact dict_bad H.toIsHull.reg K.stars (fun v => (K.hi v).trans (by norm_num)) bad) (by rw [e]; exact hd)
    (fun _ Qu => L14.Gen.exits_sound H s Qu) good fun m hm σ a b => ⟨m, hm, σ, a, b⟩
end L14.SrF
end
#print axioms L14.SrF.fin
