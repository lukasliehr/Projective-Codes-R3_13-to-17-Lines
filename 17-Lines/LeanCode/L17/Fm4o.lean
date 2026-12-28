import L17.Fm4
import L17.Fm4oK
import Lines.SrchStar

/-! # 17 lines, family 4, with the order of the start stars

A batch for the roots with the number `i` or more may forbid the first `i` stars of `Ws`: `un`, with the goal `G` that holds if one of these stars occurs. `fin`: the result, if the root number `i` is finished with the goal "`J` or one of the first `i` stars". -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L17.Fm4o
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas Fm4
theorem dgs : (List.range 6).all (fun i => ds.contains (dgr Fam4.dg i)) = true := by decide +kernel
/-- the stars before the number `i` -/
def Ea (i : ℕ) (T : Atlas 34) : Prop := Early Ws i T
theorem Ea.mono {i j : ℕ} (h : i ≤ j) {T : Atlas 34} : Ea i T → Ea j T := Early.mono h
theorem in_ds {T : Atlas 34} (I : Fam4.In T) (v : Fin 34) : (T.nbr v).card ∈ ds := by
  obtain ⟨q, -, k⟩ := I
  obtain ⟨i, hi, e⟩ := k.1 v
  rw [e]; exact List.contains_iff_mem.mp (List.all_eq_true.mp dgs i (List.mem_range.mpr hi))
theorem ctx {forb lenF M len i : ℕ} {Goal : Prop} (hd : dictHead forb lenF = true) (bad : badE tips Lines.Fours.cap 19 forb lenF 4 ds Ws i = true) (good : ∀ m < len, distinct 0 (dcode (full V0.h34 (triQ 34 17 (mapF 17 M m)))) = true)
    {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (H : IsHullA (tau V0.h34) T c0 Y R g) (K : Known T) {q : ℕ} (hq : q ∈ Fam4.qs) (k : IsClass T 6 Fam4.dg q) (E : Quo T (tau V0.h34)) (no : ¬ Ea i T)
    (goal : One M len T → Goal) : Ctx V0.h34 T (Cl forb) (fun _ => 0) M len Z G Goal ∧ ∃ v, (T.nbr v).card = 4 :=
  ctx_fam (C := Cl forb) (lm := lm) fc k (List.all_eq_true.mp fq q hq) H c0_nonneg c0_two (by norm_num) (dict_early E K.stars (fun v => (K.hi v).trans (by norm_num)) (in_ds ⟨q, hq, k⟩) bad no) hd good fun m hm σ a b => goal ⟨m, hm, σ, a, b⟩
/-- a unit -/
theorem un {i forb lenF M len P lenP e : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} {G : Atlas 34 → Prop} (hd : dictHead forb lenF = true) (bad : badE tips Lines.Fours.cap 19 forb lenF 4 ds Ws i = true)
    (good : ∀ m < len, distinct 0 (dcode (full V0.h34 (triQ 34 17 (mapF 17 M m)))) = true)
    (tab : ∀ {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ}, IsHullA (tau V0.h34) T c0 Y R g → Tammes.Sep c0 Y → Fam4.In T → Tab T (tau V0.h34) P lenP)
    (goal : ∀ T, One M len T → G T) (ea : ∀ T, Ea i T → G T) (u : Un forb M len P lenP e cs t A = true) (d : ∀ c ∈ cs, Q G (cutA c)) : Q G A := fun T Y R g H s K I => by
  by_cases no : Ea i T
  · exact Fd.of (ea T no) A
  obtain ⟨q, hq, k⟩ := I
  have E : Quo T (tau V0.h34) := (Fm4.ctx (forb := 0) (lenF := 0) (M := 0) (len := 0) (Goal := True) (by decide +kernel) (by decide +kernel) (fun _ m => absurd m (Nat.not_lt_zero _)) H K hq k fun _ => trivial).1.env.q
  have X := (ctx hd bad good H K hq k E no (goal T)).1
  exact unF (Goal := G) X (fit_fam ft k hq (List.all_eq_true.mp fq q hq) (ex_forbidF (by norm_num) H.toIsHull.reg (tab H s ⟨q, hq, k⟩) (L17.Gen.exits_sound H s X.env.q))) u fun c hc => d c hc T Y R g H s K ⟨q, hq, k⟩
theorem mono {G G' : Atlas 34 → Prop} (g : ∀ T, G T → G' T) {A : Ag} (q : Q G A) : Q G' A := fun T Y R f H s K I => Fd.imp (g T) (q T Y R f H s K I)
theorem fullW : ∀ W ∈ Ws, W.all (· != 0) = true := by decide +kernel
theorem st : startWords 9 [4, 5, 6, 7, 8, 9] Ws 4 Z G = true := by decide +kernel
/-- **The result of the family**: the roots in the order `Ws` -/
theorem fin {J : Atlas 34 → Prop} (w : ∀ (i : ℕ) (W : List ℕ), Ws[i]? = some W → Q (fun T => J T ∨ Ea i T) (root 9 Z G W)) {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ}
    (H : IsHullA (tau V0.h34) T c0 Y R g) (s : Tammes.Sep c0 Y) (K : Known T) (I : Fam4.In T) : J T := by
  obtain ⟨q, hq, k⟩ := I
  have X := Fm4.ctx (forb := 0) (lenF := 0) (M := 0) (len := 0) (Goal := J T) (by decide +kernel) (by decide +kernel) (fun _ m => absurd m (Nat.not_lt_zero _)) H K hq k fun ⟨_, m, _⟩ => absurd m (Nat.not_lt_zero _)
  exact famOrd X.1 X.2 (by norm_num) fullW st fun i W hW => w i W hW T Y R g H s K ⟨q, hq, k⟩
end L17.Fm4o
end
#print axioms L17.Fm4o.un
#print axioms L17.Fm4o.fin
