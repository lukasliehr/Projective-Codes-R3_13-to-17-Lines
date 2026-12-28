import Lines.SrchForbid
import Lines.GenForbidF

/-! # The search with small forbidden maps, fast form of the exits N: a class -/

noncomputable section
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Forbid
variable {N n : ℕ} [NeZero N] {h : N = n + n} {Goal : Atlas N → Prop} {T : Atlas N} {D : ℕ} {cost : Fin N → ℕ}

omit [NeZero N] in
/-- if no small map of the table occurs, the exits N are sound, together with the exits `X` of the other types -/
theorem ex_forbidF {P len : ℕ} {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hn : n ≤ 30) (reg : T.Regular) (tab : Tab T (tau h) P len) (ex : ExOk h Goal X T D cost) : ExOk h Goal (exitNF P len X) T D cost :=
  fun _ _ _ _ _ _ _ _ _ ok R => exitNF_sound hn reg tab ex ok R
end Lines.Gen
end
#print axioms Lines.Gen.ex_forbidF
