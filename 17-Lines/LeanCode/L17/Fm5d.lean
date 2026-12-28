import L17.Fm5o
import L17.Fm5jK
import Lines.SrchDone
import Lines.SrchCyc

/-! # 17 lines, family 5: finished states as small maps

`Pt G w`: a triangulation with the small map `w` (a code of a table) satisfies `G`. `TQ G P k`: this holds for the first `k` small maps of the table `P`: a map does not occur (`old`) or it is a finished state (`pt`, `snoc`).
`un`: a unit with the exits J whose exits N use the first `lenP` small maps of `P`. So the finished states stand in the table in the order in which they are finished, and a unit uses the states before it. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L17.Fm5d
open Lines Lines.Gen Lines.Pair Lines.Price Lines.Forbid Tammes Tammes.Hull27 Tammes.Hull27.Atlas Fm5 Fm5o
def Pt (G : Atlas 34 → Prop) (w : ℕ) : Prop := ∀ (T : Atlas 34) (Y : Fin 34 → V) (R g : Fin 34 → Fin 34 → ℝ), IsHullA (tau V0.h34) T c0 Y R g → Tammes.Sep c0 Y → Known T → Fam5.In T → ∀ ψ, Embeds T (tau V0.h34) (patK w) ψ → G T
def TQ (G : Atlas 34 → Prop) (P k : ℕ) : Prop := ∀ j < k, Pt G (codeK P j)
theorem Pt.mono {G G' : Atlas 34 → Prop} (g : ∀ T, G T → G' T) {w : ℕ} (p : Pt G w) : Pt G' w := fun T Y R f H s K I ψ e => g T (p T Y R f H s K I ψ e)
theorem TQ.mono {G G' : Atlas 34 → Prop} (g : ∀ T, G T → G' T) {P k : ℕ} (t : TQ G P k) : TQ G' P k := fun j hj => (t j hj).mono g
/-- small maps that do not occur -/
theorem old {G : Atlas 34 → Prop} {P k : ℕ} (tab : ∀ {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ}, IsHullA (tau V0.h34) T c0 Y R g → Tammes.Sep c0 Y → Fam5.In T → Tab T (tau V0.h34) P k) : TQ G P k :=
  fun j hj _ _ _ _ H s _ I ψ e => (tab H s I j hj ψ e).elim
set_option exponentiation.threshold 2000 in
/-- the first `k` small maps of `P` are the table `P'` -/
theorem TQ.pre {G : Atlas 34 → Prop} {P P' k : ℕ} (t : TQ G P' k) (e : Nat.beq (Nat.mod P (Nat.shiftLeft 1 (Nat.mul 1024 k))) P' = true) : TQ G P k := fun j hj => by
  have e := Gen.beq_iff.mp e
  have : codeK P j = codeK P' j := by
    rw [← e]
    show P >>> (1024 * j) % 2 ^ 1024 = (P % 1 <<< (1024 * k)) >>> (1024 * j) % 2 ^ 1024
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases hi : i < 1024
    · rw [decide_eq_true (show 1024 * j + i < 1024 * k by omega), Bool.true_and]
    · simp [hi]
  rw [this]; exact t j hj
theorem TQ.snoc {G : Atlas 34 → Prop} {P k : ℕ} (t : TQ G P k) (p : Pt G (codeK P k)) : TQ G P (k + 1) := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
  · exact t j h
  · exact p
theorem TQ.le {G : Atlas 34 → Prop} {P k k' : ℕ} (t : TQ G P k) (h : k' ≤ k) : TQ G P k' := fun j hj => t j (hj.trans_le h)
/-- the same small map in another table -/
theorem Pt.eq {G : Atlas 34 → Prop} {w w' : ℕ} (p : Pt G w) (e : Nat.beq w' w = true) : Pt G w' := Gen.beq_iff.mp e ▸ p
theorem ctx0 {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ} (G : Prop) (H : IsHullA (tau V0.h34) T c0 Y R g) (K : Known T) (I : Fam5.In T) : Ctx V0.h34 T (Cl 0) (fun _ => 0) 0 0 Z Fm5.G G := by
  obtain ⟨q, hq, k⟩ := I
  exact (Fm5.ctx (forb := 0) (lenF := 0) (M := 0) (len := 0) (Goal := G) (by decide +kernel) (by decide +kernel) (fun _ m => absurd m (Nat.not_lt_zero _)) H K hq k fun ⟨_, m, _⟩ => absurd m (Nat.not_lt_zero _)).1
/-- a finished state -/
theorem pt {G : Atlas 34 → Prop} {w m : ℕ} {c : Cut} (q : Q G (cutA c)) (ok : made 9 Z Fm5.G m (patK w) c = true) : Pt G w := fun T Y R g H s K I _ e => done_tab (ctx0 (G T) H K I) ok (q T Y R g H s K I) e
/-- a unit -/
theorem un {Ws : List (List ℕ)} {i forb lenF M len P lenP e : ℕ} {cs : List Cut} {t : List ℕ} {A : Ag} {G : Atlas 34 → Prop} (hd : dictHead forb lenF = true) (bad : badE tips Lines.Fours.cap 19 forb lenF 5 ds Ws i = true)
    (good : ∀ m < len, distinct 0 (dcode (full V0.h34 (triQ 34 17 (mapF 17 M m)))) = true) (tab : TQ G P lenP) (goal : ∀ T, One M len T → G T) (ea : ∀ T, Ea Ws i T → G T) (u : Fm5j.Un forb M len P lenP e cs t A = true)
    (d : ∀ c ∈ cs, Q G (cutA c)) : Q G A := fun T Y R g H s K I => by
  by_cases no : Ea Ws i T
  · exact Fd.of (ea T no) A
  have tb : TabG T (tau V0.h34) P lenP (G T) := fun j hj => tab j hj T Y R g H s K I
  obtain ⟨q, hq, k⟩ := I
  have E : Quo T (tau V0.h34) := (ctx0 True H K ⟨q, hq, k⟩).env.q
  have X := (Fm5o.ctx hd bad good H K hq k E no (goal T)).1
  exact unF (Goal := G) X (ex_cyc H.toIsHull.sphere (fit_fam ft k hq (List.all_eq_true.mp fq q hq) (ex_done (by norm_num) H.toIsHull.reg tb (L17.Gen.exits_sound H s X.env.q)))) u fun c hc => d c hc T Y R g H s K ⟨q, hq, k⟩
end L17.Fm5d
end
#print axioms L17.Fm5d.un
#print axioms L17.Fm5d.pt
#print axioms L17.Fm5d.TQ.pre
