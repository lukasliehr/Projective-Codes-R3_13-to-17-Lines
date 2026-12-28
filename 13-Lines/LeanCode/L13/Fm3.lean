import L13.Fm3K
import L13.Fam3
import L13.Len
import L13.Facts
import Lines.SrchFam
import Lines.SrchForbidF
import Lines.SrchMap

/-! # 13 lines: one search for a family of 70 classes

`Q G A`: the state `A` is finished for all triangulations of the family, with the result `G`. `un`: a unit of a batch. `fin`: the result, if all start words are finished. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L13.Fm3
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
/-- the triangulation is one of the maps of `M` -/
def One (M len : ℕ) (T : Atlas 26) : Prop := ∃ m < len, ∃ σ, Comm h26 σ ∧ Shows T σ (full h26 (triQ 26 13 (mapF 13 M m)))
def Q (G : Atlas 26 → Prop) (A : Ag) : Prop := ∀ (T : Atlas 26) (Y : Fin 26 → V) (R g : Fin 26 → Fin 26 → ℝ), IsHullA (tau h26) T c0 Y R g → Tammes.Sep c0 Y → Known T → Fam3.In T → Fd h26 T 9 (G T) A
/-- the largest numbers -/
def lm : List ℕ := [0, 0, 0, 2, 4, 8, 11, 6, 2, 1]
theorem fc : famC 13 (Cl 0) 7 Fam3.dg Z G 3 0 lm = true := by decide +kernel
theorem fq : (Fam3.qs.all fun q => clsF (Cl 0) 7 Fam3.dg 0 lm q) = true := by decide +kernel
theorem ft : famT 128 14 3 7 TB 1180591620717411303423 7 Fam3.dg Fam3.qs = true := by decide +kernel
theorem ctx {forb lenF M len : ℕ} {Goal : Prop} (hd : dictHead forb lenF = true) (bad : badAll tips Lines.Fours.cap 19 forb lenF = true) (good : ∀ m < len, distinct 0 (dcode (full h26 (triQ 26 13 (mapF 13 M m)))) = true)
    {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ} (H : IsHullA (tau h26) T c0 Y R g) (K : Known T) {q : ℕ} (hq : q ∈ Fam3.qs) (k : IsClass T 7 Fam3.dg q)
    (goal : One M len T → Goal) : Ctx h26 T (Cl forb) (fun _ => 0) M len Z G Goal ∧ ∃ v, (T.nbr v).card = 3 :=
  ctx_fam (C := Cl forb) (lm := lm) fc k (List.all_eq_true.mp fq q hq) H c0_nonneg c0_two (by norm_num) (dict_bad H.toIsHull.reg K.stars (fun v => (K.hi v).trans (by norm_num)) bad) hd good fun m hm σ a b => goal ⟨m, hm, σ, a, b⟩
/-- a unit -/
theorem un {forb lenF M len P lenP e : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} {G : Atlas 26 → Prop} (hd : dictHead forb lenF = true) (bad : badAll tips Lines.Fours.cap 19 forb lenF = true)
    (good : ∀ m < len, distinct 0 (dcode (full h26 (triQ 26 13 (mapF 13 M m)))) = true)
    (tab : ∀ {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}, IsHullA (tau h26) T c0 Y R g → Tammes.Sep c0 Y → Fam3.In T → Tab T (tau h26) P lenP)
    (goal : ∀ T, One M len T → G T) (u : Un forb M len P lenP e cs t A = true) (d : ∀ c ∈ cs, Q G (cutA c)) : Q G A := fun T Y R g H s K I => by
  obtain ⟨q, hq, k⟩ := I
  have X := (ctx hd bad good H K hq k (goal T)).1
  exact unF (Goal := G) X (fit_fam ft k hq (List.all_eq_true.mp fq q hq) (ex_forbidF (by norm_num) H.toIsHull.reg (tab H s ⟨q, hq, k⟩) (L13.Gen.exits_sound H s X.env.q))) u fun c hc => d c hc T Y R g H s K ⟨q, hq, k⟩
theorem mc {G : Atlas 26 → Prop} {a : Cut} {l : List Cut} (p : Q G (cutA a)) (q : ∀ c ∈ l, Q G (cutA c)) : ∀ c ∈ a :: l, Q G (cutA c) := List.forall_mem_cons.mpr ⟨p, q⟩
theorem nc {G : Atlas 26 → Prop} : ∀ c ∈ ([] : List Cut), Q G (cutA c) := fun _ m => absurd m List.not_mem_nil
/-- **The result of the family** -/
theorem fin {J : Atlas 26 → Prop} {Wl : List (List ℕ)} (st : startWords 9 [3, 4, 5, 6, 7, 8, 9] Wl 3 Z G = true) (w : ∀ W ∈ Wl, Q J (Gen.root 9 Z G W)) {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}
    (H : IsHullA (tau h26) T c0 Y R g) (s : Tammes.Sep c0 Y) (K : Known T) (I : Fam3.In T) : J T := by
  obtain ⟨q, hq, k⟩ := I
  have X := ctx (forb := 0) (lenF := 0) (M := 0) (len := 0) (Goal := J T) (by decide +kernel) (by decide +kernel) (fun _ m => absurd m (Nat.not_lt_zero _)) H K hq k fun ⟨_, m, _⟩ => absurd m (Nat.not_lt_zero _)
  exact famAll (Goal := J) X.1 X.2 (by norm_num) st fun W hW => w W hW T Y R g H s K ⟨q, hq, k⟩
end L13.Fm3
end
#print axioms L13.Fm3.un
#print axioms L13.Fm3.fin
