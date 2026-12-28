module
public import Lines.CertPairHeadK

/-! # Trees for one triangulation with a choice of the labels: the checker

The proof is in `Lines/CertSym.lean`. -/
@[expose] public noncomputable section
namespace Rows.Symmetry
open Tammes Tammes.CertK Tammes.CertK.Row Lines Lines.Pair
open Tammes.CertK.Blk (nth)
/-- The checker of one tree. The leaf `L (65536 + j)` excludes the box by the choice of the labels; `leaf` treats the other exits. -/
def runMax (one : Rq → Nat → Bool) (leaf : Nat → Bool → Nat → Bool) (e E : Nat)
    (AU : List (Nat × Nat)) : Tr → Bool → Nat → Bool
  | .X C, _, Z => one C (salt Z C.R.M)
  | .L i, on, Z =>
    if i < 65536 then leaf i on Z else
      let j := i-65536
      on && decide (j < AU.length) && decide (e < E) &&
        decide (fld Z e / 4096 ≠ 3072) &&
        decide (fld Z e / 4096 < fld Z (im (nth (0,0) AU j).2 e) % 4096)
  | .S i sg cut J a o, on, Z =>
    let f := fld Z i
    let A := if sg = 1 then high f cut else low f cut
    let O := if sg = 1 then low f cut else high f cut
    decide (cut < 4096) && decide (i < E) &&
      runMax one leaf e E AU a (on && (J.isEmpty || decide (sg = 1 ∧ i = e))) (put Z i A) &&
      putA Z i O E AU.length AU (runMax one leaf e E AU o on) J (put Z i O)

/-- A start or exit carries a box and whether a representative satisfying
the choice of the labels is required. Final exits set the bit to false. -/
abbrev Entry := Nat × Bool

def ordinary (E : Nat) (l : List Entry) (i : Nat) (on : Bool) (Z : Nat) : Bool :=
  let t := nth (0,false) l i
  decide (i < l.length) && (!t.2 || on) && subX Z t.1 E

/-- All edges go to a later subtree or a final exit. As `Lines.Pair.Chn`,
with a mark on the starts and exits. -/
inductive Chain (one : Rq → Nat → Bool) (e E : Nat) (AU : List (Nat × Nat)) (ends : List Entry) : List Entry → Prop
  | done : Chain one e E AU ends ends
  | step {l : List Entry} {Z : Nat} {on : Bool} {t : Tr}
      (tail : Chain one e E AU ends l)
      (ok : runMax one (ordinary E l) e E AU t on Z = true) :
      Chain one e E AU ends ((Z,on)::l)

end Rows.Symmetry
