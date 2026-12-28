module

public meta import Lines.CertPairCertText
public import Lines.CertPairCertText
public import Lines.CertSymK

/-! # Parts of a large tree with a choice of the labels, in modules of their own

`sym_parts e T H "…"`: subtrees of the tree of one map. The map, its symmetries and paths are those of the certificate `H.p0` (module with the upper part of the tree, `pair_certs_paths`); the exits of the
upper part are the starts of these subtrees. The block number `k` declares the exits `Exk` and the chain of boxes `chk_0`. `Lines/CertSym.lean` puts the parts together. -/

public meta section
open Lean Elab Command

namespace Lines.Pair.CertText
open Tammes.Text (num declare listE)
open Tammes.CertK.Blk.Text (nat unzig fits raw)

def entT := mkApp2 (mkConst ``Prod [0,0]) natE (mkConst ``Bool)
def bitE (b : Bool) := mkConst (if b then ``Bool.true else ``Bool.false)
def entry (z : Nat) (b : Bool) := mkApp4 (mkConst ``Prod.mk [0,0]) natE (mkConst ``Bool) (nat z) (bitE b)

partial def symTree (g : Nat → Nat) (e E : Nat) (im : Nat → Nat → Nat) (rows : Array Expr)
    (p r : Nat) (X : Array Nat) (on : Bool) (L : Array (Nat × Array Nat × Bool)) :
    CommandElabM (Expr × Nat × Nat × Array (Nat × Array Nat × Bool)) := do
  let ty := ln ++ `Tr
  match g p with
  | 0 => return (mkApp (mkConst (ty ++ `X)) rows[r]!,p+1,r+1,L)
  | 1 =>
    let i := g (p+1); let sg := g (p+2); let cut := g (p+3)+256*g (p+4)
    let k := g (p+5); let J := (Array.range k).map (fun h => g (p+6+h))
    let f := X[i]!; let lo := f%4096+4096*cut; let hi := cut+4096*(f/4096)
    let A := X.set! i (if sg==1 then hi else lo)
    let v := if sg==1 then lo else hi
    let O := J.foldl (fun Z j => Z.set! (im j i) v) (X.set! i v)
    let (a,p1,r1,L) ← symTree g e E im rows (p+6+k) r A (on && (J.isEmpty || (sg==1 && i==e))) L
    let (o,p2,r2,L) ← symTree g e E im rows p1 r1 O on L
    return (mkAppN (mkConst (ty ++ `S)) #[nat i,nat sg,nat cut,natL J,a,o],p2,r2,L)
  | 2 =>
    let idx := g (p+1)+256*g (p+2)
    return (mkApp (mkConst (ty ++ `L)) (nat idx),p+3,r,L.push (idx,X,on))
  | 3 => return (mkApp (mkConst (ty ++ `L)) (nat (65536+g (p+1))),p+2,r,L)
  | x => throwError "unknown symmetry-tree opcode {x}"

def symPartsCmd (e : Nat) (T Hd : Ident) (t : String) : CommandElabM Unit := do
  let time := pairs.time.get (← getOptions)
  let B := raw t
  let g (i : Nat) : Nat := (B.get! i).toNat
  let tT ← liftTermElabM <| Term.elabTerm T none
  let ns ← getCurrNamespace
  let c (x : String) (k : Nat) : Expr := mkConst (ns ++ Name.mkSimple s!"{x}{k}")
  let hP := mkConst (Hd.getId ++ `P0); let hAU := mkConst (Hd.getId ++ `AU0); let tP := mkConst (Hd.getId ++ `PT0)
  
  let mut p := 0
  let mut k := 0
  while p < B.size do
    -- the paths and the map: only read
    let m := g p
    p := p + 1
    for _ in [0:m] do p := p + 3 + g p
    let n := g p; let E := g (p + 1); let H := 2 * n - 2
    let f := p + 2
    let e0 := f + 3 * H
    let ed := ((List.range E).map fun e => (g (e0 + 2 * e), g (e0 + 2 * e + 1))).toArray
    let nA := g (e0 + 2 * E)
    let a0 := e0 + 2 * E + 1
    p := a0 + nA * (n + E)
    -- the exits
    let nL := g p
    let pL := p + 1
    declare (listT entT) s!"Ex{k}" (listE entT ((Array.range nL).map fun i => entry (num B (pL + 3*E*i) (pL + 3*E*(i+1))) (g (pL + 3*E*nL+i) == 1)))
    p := pL + (3 * E + 1) * nL
    let np := g p + 256 * g (p + 1)
    p := p + 2
    -- the rows
    let R := num B p (p + 3); let nq := g (p + 3); let len := num B (p + 4) (p + 8); let pt := p + 8
    let pw := pt + len
    let Z0 := (Array.range E).map fun e => num B (pw + 2 * n * R + 3 * E * R + 2 * E * R + 2 * E * R + 2 * E * R + 3 * E * R + 5 * H * R + H * R + 2 * nq * R + 3 * e) (pw + 2 * n * R + 3 * E * R + 2 * E * R + 2 * E * R + 2 * E * R + 3 * E * R + 5 * H * R + H * R + 2 * nq * R + 3 * e + 3)
    let p0 := pw + 2 * n * R; let pn := p0 + 3 * E * R; let pq := pn + 2 * E * R; let pb := pq + 2 * E * R; let pa := pb + 2 * E * R; let pm := pa + 3 * E * R; let pk := pm + 5 * H * R
    let pp := pk + H * R
    let col (o c pl r c' : Nat) : Nat := Id.run do
      let mut v := 0
      for i in [0:pl] do v := v ||| g (o + (i * c + c') * R + r) <<< (8 * i)
      return v
    let mut rows : Array Expr := #[]
    for r in [0:R] do
      let w := (List.range n).toArray.map fun v => unzig (col pw n 2 r v)
      let mut Wt := 0
      for v in [0:n] do Wt := Wt ||| (← fits (w[v]! + 16384).toNat 15 "w") <<< (20 * v)
      let mut A := 0; let mut b := 0; let mut b' := 0; let mut nn := 0; let mut q := 0; let mut X : Array Nat := #[]; let mut Al : Array Nat := #[]
      let sgn (c : Int) : Nat := if 0 ≤ c then 1 <<< 19 else 0
      for i in [0:E] do
        let e := E - 1 - i
        let (u, v) := ed[e]!
        let n0 := unzig (col p0 E 3 r e); let a := w[u]! + w[v % n]! + n0; let q1 := unzig (col pq E 2 r e); let b1 := unzig (col pb E 2 r e)
        let a1 := unzig (col pa E 3 r e); let b2 := (a1 >>> 1) - b1
        A := A <<< 20 ||| (← fits a.natAbs 17 "W") ||| sgn a
        b := b <<< 20 ||| (← fits b1.natAbs 14 "b") ||| sgn b1
        b' := b' <<< 20 ||| (← fits b2.natAbs 14 "b'") ||| sgn b2
        nn := nn <<< 20 ||| (← fits (col pn E 2 r e) 14 "n")
        q := q <<< 20 ||| (← fits q1.natAbs 14 "q") ||| sgn q1
        if n0 < 0 || q1 < 0 then X := X.push (20 * e)
        if a1 % 2 != 0 then Al := Al.push e
      let mut M := 0
      for i in [0:H] do
        let f := H - 1 - i
        M := M <<< 48 ||| (← fits (col pm H 5 r f) 35 "m") ||| (← fits (g (pk + f * R + r)) 3 "grid") <<< 40
      let Q := (List.range nq).toArray.map fun j => col pp nq 2 r j
      let rw := mkAppN (mkConst (rs ++ `Rw ++ `mk)) #[nat Wt, nat A, nat (b ||| b' <<< (20 * E)), nat nn, nat q, nat M, natL X.reverse]
      rows := rows.push (mkAppN (mkConst (ln ++ `Rq ++ `mk)) #[rw, natL Al.reverse, natL (if Q.all (· == 0) then #[] else Q)])
    -- the parts
    let im (j e : Nat) : Nat := g (a0 + j * (n + E) + n + e)
    let mut trs : Array Expr := #[]; let mut W : Array (Array Nat) := (Array.range np).map fun _ => Z0
    let mut modes := Array.replicate np false
    modes := modes.set! 0 (g (pp + 2*nq*R + 3*E) == 1)
    let mut q := pt; let mut r0 := 0
    for j in [0:np] do
      let (t, q', r', L) ← symTree g e E im rows q r0 W[j]! modes[j]! #[]
      trs := trs.push t; q := q'; r0 := r'
      for (i, X, mode) in L do
        if j+1+i < np then
          W := W.set! (j+1+i) X
          modes := modes.set! (j+1+i) mode
    unless q == pw && r0 == R do throwError "tree: {q} bytes, {r0} rows; expected {pw}, {R}"
    p := pp + 2 * nq * R + 3 * E + 1
    let one := mkApp3 (mkConst (ln ++ `one)) tT tP (hP)
    let cW (j : Nat) : Expr := if j == np then c "Ex" k else c s!"W{k}_" j
    let ch := mkAppN (mkConst ``Rows.Symmetry.Chain) #[one,nat e,nat E,hAU,c "Ex" k]
    declare (mkApp ch (cW np)) s!"ch{k}_{np}" (mkAppN (mkConst ``Rows.Symmetry.Chain.done) #[one,nat e,nat E,hAU,c "Ex" k])
    for i in [0:np] do
      let j := np-1-i; let z := sum 24 E fun v => W[j]![v]!
      let mode := bitE modes[j]!
      declare (listT entT) s!"W{k}_{j}" (mkApp3 (mkConst ``List.cons [0]) entT (entry z modes[j]!) (cW (j+1)))
      declare (mkConst (ln ++ `Tr)) s!"tr{k}_{j}" trs[j]!
      let leaf := mkApp2 (mkConst ``Rows.Symmetry.ordinary) (nat E) (cW (j+1))
      thmB s!"hr{k}_{j}" (mkAppN (mkConst ``Rows.Symmetry.runMax) #[one,leaf,nat e,nat E,hAU,c s!"tr{k}_" j,mode,nat z]) time
      declare (mkApp ch (cW j)) s!"ch{k}_{j}" (mkAppN (mkConst ``Rows.Symmetry.Chain.step)
        #[one,nat e,nat E,hAU,c "Ex" k,cW (j+1),nat z,mode,c s!"tr{k}_" j,c s!"ch{k}_" (j+1),c s!"hr{k}_" j])
    k := k + 1

elab "sym_parts " e:num T:ident H:ident t:str : command => symPartsCmd e.getNat T H t.getString
end Lines.Pair.CertText
end
