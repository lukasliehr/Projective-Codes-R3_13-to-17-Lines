import Lines.SrchJoin
import Lines.GenForbid

/-! # The search with small forbidden maps: a class

`Tab T τ P len`: none of the `len` small maps of the table `P` occurs. `ex_forbid`: then the exits N are sound, together with the exits `X` of the other types. -/

noncomputable section
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Forbid
variable {N n : ℕ} [NeZero N] {h : N = n + n} {Goal : Atlas N → Prop} {T : Atlas N} {D : ℕ} {cost : Fin N → ℕ}

/-- no small map of the table occurs -/
def Tab (T : Atlas N) (τ : Equiv.Perm (Fin N)) (P len : ℕ) : Prop := ∀ j < len, None T τ (patAt P j)

omit [NeZero N] in
theorem ex_forbid {P len : ℕ} {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (reg : T.Regular) (tab : Tab T (tau h) P len) (ex : ExOk h Goal X T D cost) : ExOk h Goal (exitN P len X) T D cost :=
  fun _ _ _ _ _ _ _ _ _ ok R => exitN_sound1 reg tab ex ok R
end Lines.Gen
#print axioms Lines.Gen.ex_forbid
