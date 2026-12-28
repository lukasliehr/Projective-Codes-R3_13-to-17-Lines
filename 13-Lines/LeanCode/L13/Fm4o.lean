import L13.Fm4
import Lines.SrchStar

/-! # 13 lines, family 4, with the order of the start stars

The list `Ws` of the start stars is a variable, because the search finds it while the first batches are built: a batch has the first `i` stars, `take` leads to the whole list. A batch for the roots with the number `i` or more may forbid these stars: `un`, with the goal `G` that holds if one of these stars occurs. `fin`: the result, if the root number `i` is finished with the goal "`J` or one of the first `i` stars". -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L13.Fm4o
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas Fm4
/-- the numbers of the stars -/
def ds : List ℕ := [4, 5, 6, 7, 8, 9]
/-- the stars of the list `Ws` before the number `i` -/
def Ea (Ws : List (List ℕ)) (i : ℕ) (T : Atlas 26) : Prop := Early Ws i T
/-- the first `i` stars of the list -/
theorem Ea.take {Ws : List (List ℕ)} {i : ℕ} {T : Atlas 26} : Ea (Ws.take i) i T → Ea Ws i T := fun ⟨j, hj, W, h, o⟩ => ⟨j, hj, W, by rwa [List.getElem?_take_of_lt hj] at h, o⟩
theorem Ea.mono {Ws : List (List ℕ)} {i j : ℕ} (h : i ≤ j) {T : Atlas 26} : Ea Ws i T → Ea Ws j T := Early.mono h
theorem dgs : (List.range 6).all (fun i => ds.contains (dgr Fam4.dg i)) = true := by decide +kernel
theorem in_ds {T : Atlas 26} (I : Fam4.In T) (v : Fin 26) : (T.nbr v).card ∈ ds := by
  obtain ⟨q, -, k⟩ := I
  obtain ⟨i, hi, e⟩ := k.1 v
  rw [e]; exact List.contains_iff_mem.mp (List.all_eq_true.mp dgs i (List.mem_range.mpr hi))
theorem ctx {Ws : List (List ℕ)} {forb lenF M len i : ℕ} {Goal : Prop} (hd : dictHead forb lenF = true) (bad : badE tips Lines.Fours.cap 19 forb lenF 4 ds Ws i = true) (good : ∀ m < len, distinct 0 (dcode (full h26 (triQ 26 13 (mapF 13 M m)))) = true)
    {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ} (H : IsHullA (tau h26) T c0 Y R g) (K : Known T) {q : ℕ} (hq : q ∈ Fam4.qs) (k : IsClass T 6 Fam4.dg q) (E : Quo T (tau h26)) (no : ¬ Ea Ws i T)
    (goal : One M len T → Goal) : Ctx h26 T (Cl forb) (fun _ => 0) M len Z G Goal ∧ ∃ v, (T.nbr v).card = 4 :=
  ctx_fam (C := Cl forb) (lm := lm) fc k (List.all_eq_true.mp fq q hq) H c0_nonneg c0_two (by norm_num) (dict_early E K.stars (fun v => (K.hi v).trans (by norm_num)) (in_ds ⟨q, hq, k⟩) bad no) hd good fun m hm σ a b => goal ⟨m, hm, σ, a, b⟩
/-- a unit -/
theorem un {Ws : List (List ℕ)} {i forb lenF M len P lenP e : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} {G : Atlas 26 → Prop} (hd : dictHead forb lenF = true) (bad : badE tips Lines.Fours.cap 19 forb lenF 4 ds Ws i = true)
    (good : ∀ m < len, distinct 0 (dcode (full h26 (triQ 26 13 (mapF 13 M m)))) = true)
    (tab : ∀ {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}, IsHullA (tau h26) T c0 Y R g → Tammes.Sep c0 Y → Fam4.In T → Tab T (tau h26) P lenP)
    (goal : ∀ T, One M len T → G T) (ea : ∀ T, Ea Ws i T → G T) (u : Un forb M len P lenP e cs t A = true) (d : ∀ c ∈ cs, Fm4.Q G (cutA c)) : Fm4.Q G A := fun T Y R g H s K I => by
  by_cases no : Ea Ws i T
  · exact Fd.of (ea T no) A
  obtain ⟨q, hq, k⟩ := I
  have E : Quo T (tau h26) := (Fm4.ctx (forb := 0) (lenF := 0) (M := 0) (len := 0) (Goal := True) (by decide +kernel) (by decide +kernel) (fun _ m => absurd m (Nat.not_lt_zero _)) H K hq k fun _ => trivial).1.env.q
  have X := (ctx hd bad good H K hq k E no (goal T)).1
  exact unF (Goal := G) X (fit_fam ft k hq (List.all_eq_true.mp fq q hq) (ex_forbidF (by norm_num) H.toIsHull.reg (tab H s ⟨q, hq, k⟩) (L13.Gen.exits_sound H s X.env.q))) u fun c hc => d c hc T Y R g H s K ⟨q, hq, k⟩
theorem mono {G G' : Atlas 26 → Prop} (g : ∀ T, G T → G' T) {A : Ag} (q : Fm4.Q G A) : Fm4.Q G' A := fun T Y R f H s K I => Fd.imp (g T) (q T Y R f H s K I)
/-- **The result of the family**: the roots in the order `Ws` -/
theorem fin {J : Atlas 26 → Prop} {Ws : List (List ℕ)} (fullW : (Ws.all fun W => W.all (· != 0)) = true) (st : startWords 9 [4, 5, 6, 7, 8, 9] Ws 4 Z G = true) (w : ∀ (i : ℕ) (W : List ℕ), Ws[i]? = some W → Fm4.Q (fun T => J T ∨ Ea Ws i T) (Gen.root 9 Z G W)) {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}
    (H : IsHullA (tau h26) T c0 Y R g) (s : Tammes.Sep c0 Y) (K : Known T) (I : Fam4.In T) : J T := by
  obtain ⟨q, hq, k⟩ := I
  have X := Fm4.ctx (forb := 0) (lenF := 0) (M := 0) (len := 0) (Goal := J T) (by decide +kernel) (by decide +kernel) (fun _ m => absurd m (Nat.not_lt_zero _)) H K hq k fun ⟨_, m, _⟩ => absurd m (Nat.not_lt_zero _)
  exact famOrd X.1 X.2 (by norm_num) (List.all_eq_true.mp fullW) st fun i W hW => w i W hW T Y R g H s K ⟨q, hq, k⟩
end L13.Fm4o
end
#print axioms L13.Fm4o.un
#print axioms L13.Fm4o.fin
