import L17.Fm4K
import L17.Fam4
import L17.Len
import L17.Facts
import Lines.SrchFam
import Lines.SrchForbidF
import Lines.SrchMap

/-! # 17 lines: one search for a family of 119 classes

`Q G A`: the state `A` is finished for all triangulations of the family, with the result `G`. `un`: a unit of a batch. `fin`: the result, if all start words are finished. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L17.Fm4
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
/-- the triangulation is one of the maps of `M` -/
def One (M len : ℕ) (T : Atlas 34) : Prop := ∃ m < len, ∃ σ, Comm V0.h34 σ ∧ Shows T σ (full V0.h34 (triQ 34 17 (mapF 17 M m)))
def Q (G : Atlas 34 → Prop) (A : Ag) : Prop := ∀ (T : Atlas 34) (Y : Fin 34 → V) (R g : Fin 34 → Fin 34 → ℝ), IsHullA (tau V0.h34) T c0 Y R g → Tammes.Sep c0 Y → Known T → Fam4.In T → Fd V0.h34 T 9 (G T) A
/-- the largest numbers -/
def lm : List ℕ := [0, 0, 0, 0, 7, 11, 14, 9, 3, 1]
theorem fc : famC 17 (Cl 0) 6 Fam4.dg Z G 4 0 lm = true := by decide +kernel
theorem fq : (Fam4.qs.all fun q => clsF (Cl 0) 6 Fam4.dg 0 lm q) = true := by decide +kernel
theorem ft : famT 128 18 4 6 TB 664613997892457936451903530140172287 6 Fam4.dg Fam4.qs = true := by decide +kernel
theorem ctx {forb lenF M len : ℕ} {Goal : Prop} (hd : dictHead forb lenF = true) (bad : badAll tips Lines.Fours.cap 19 forb lenF = true) (good : ∀ m < len, distinct 0 (dcode (full V0.h34 (triQ 34 17 (mapF 17 M m)))) = true)
    {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA (tau V0.h34) T c0 Y R g) (K : Known T) {q : ℕ} (hq : q ∈ Fam4.qs) (k : IsClass T 6 Fam4.dg q)
    (goal : One M len T → Goal) : Ctx V0.h34 T (Cl forb) (fun _ => 0) M len Z G Goal ∧ ∃ v, (T.nbr v).card = 4 :=
  ctx_fam (C := Cl forb) (lm := lm) fc k (List.all_eq_true.mp fq q hq) H c0_nonneg c0_two (by norm_num) (dict_bad H.toIsHull.reg K.stars (fun v => (K.hi v).trans (by norm_num)) bad) hd good fun m hm σ a b => goal ⟨m, hm, σ, a, b⟩
/-- a unit -/
theorem un {forb lenF M len P lenP e : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} {G : Atlas 34 → Prop} (hd : dictHead forb lenF = true) (bad : badAll tips Lines.Fours.cap 19 forb lenF = true)
    (good : ∀ m < len, distinct 0 (dcode (full V0.h34 (triQ 34 17 (mapF 17 M m)))) = true)
    (tab : ∀ {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ}, IsHullA (tau V0.h34) T c0 Y R g → Tammes.Sep c0 Y → Fam4.In T → Tab T (tau V0.h34) P lenP)
    (goal : ∀ T, One M len T → G T) (u : Un forb M len P lenP e cs t A = true) (d : ∀ c ∈ cs, Q G (cutA c)) : Q G A := fun T Y R g H s K I => by
  obtain ⟨q, hq, k⟩ := I
  have X := (ctx hd bad good H K hq k (goal T)).1
  exact unF (Goal := G) X (fit_fam ft k hq (List.all_eq_true.mp fq q hq) (ex_forbidF (by norm_num) H.toIsHull.reg (tab H s ⟨q, hq, k⟩) (L17.Gen.exits_sound H s X.env.q))) u fun c hc => d c hc T Y R g H s K ⟨q, hq, k⟩
theorem mc {G : Atlas 34 → Prop} {a : Cut} {l : List Cut} (p : Q G (cutA a)) (q : ∀ c ∈ l, Q G (cutA c)) : ∀ c ∈ a :: l, Q G (cutA c) := List.forall_mem_cons.mpr ⟨p, q⟩
theorem nc {G : Atlas 34 → Prop} : ∀ c ∈ ([] : List Cut), Q G (cutA c) := fun _ m => absurd m List.not_mem_nil
/-- **The result of the family** -/
theorem fin {J : Atlas 34 → Prop} {Wl : List (List ℕ)} (st : startWords 9 [4, 5, 6, 7, 8, 9] Wl 4 Z G = true) (w : ∀ W ∈ Wl, Q J (root 9 Z G W)) {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ}
    (H : IsHullA (tau V0.h34) T c0 Y R g) (s : Tammes.Sep c0 Y) (K : Known T) (I : Fam4.In T) : J T := by
  obtain ⟨q, hq, k⟩ := I
  have X := ctx (forb := 0) (lenF := 0) (M := 0) (len := 0) (Goal := J T) (by decide +kernel) (by decide +kernel) (fun _ m => absurd m (Nat.not_lt_zero _)) H K hq k fun ⟨_, m, _⟩ => absurd m (Nat.not_lt_zero _)
  exact famAll (Goal := J) X.1 X.2 (by norm_num) st fun W hW => w W hW T Y R g H s K ⟨q, hq, k⟩
end L17.Fm4
end
#print axioms L17.Fm4.un
#print axioms L17.Fm4.fin
