import Lines.CertSymK
import Lines.CertPairPart

/-! # Trees for one triangulation with a choice of the labels

A triangulation has symmetries, and a configuration with this triangulation can be labelled in several ways. The labels are chosen so that the length of the edge `e` is the largest among those of its images (`MaxAt`, `root_into`).
A box in which the bounds contradict this choice is excluded (`strict_exit`). A mark of the box says whether the choice still holds there: a division that uses the symmetries of the box may change the labels.
`runMax_sound`: a tree of boxes; `chain_sound`, `modules_sound`: trees that are stored in parts; `finish`: the result, in the form of `Lines.Pair.Into`. -/

noncomputable section
namespace Rows.Symmetry
open Tammes Tammes.CertK Tammes.CertK.Row Lines Lines.Pair Hull27
open Tammes.CertK.Blk (nth)
variable {n N : ℕ} [NeZero N] (h : N = n+n) {c0 : ℝ} {F : ℕ} {EL : List (ℕ × ℕ)}

def MaxAt (c0 : ℝ) (EL : List (ℕ × ℕ)) (Ps : List ℕ) (e : ℕ)
    (X : Fin n → V) (s : Equiv.Perm (Fin N)) : Prop :=
  ∀ P ∈ Ps, xe h c0 X s EL (im P e) ≤ xe h c0 X s EL e

/-- Only closure on the images of one edge is required.  The returned change of
numbering is one of the checked face symmetries; the underlying X is fixed. -/
theorem choose {Ps : List ℕ} {Z e : ℕ} {X : Fin n → V} {s : Equiv.Perm (Fin N)}
    (C : Cfg h c0 F EL Z X s) (ne : Ps ≠ []) (he : e < EL.length)
    (aut : ∀ P ∈ Ps, AutQ h F EL P) (stable : ∀ P ∈ Ps, Lines.Pair.stab Z P EL.length = true)
    (closed : ∀ P ∈ Ps, ∀ Q ∈ Ps, ∃ U ∈ Ps, im P (im Q e) = im U e) :
    ∃ (ρ : Equiv.Perm (Fin N)) (P : ℕ), P ∈ Ps ∧ Comm h ρ ∧
      (∀ f ∈ full h (triQ N n F), HasT (full h (triQ N n F)) (ρ f.1) (ρ f.2.1) (ρ f.2.2)) ∧
      (∀ i < EL.length, xe h c0 X (ρ.trans s) EL i = xe h c0 X s EL (im P i)) ∧
      Cfg h c0 F EL Z X (ρ.trans s) ∧ MaxAt h c0 EL Ps e X (ρ.trans s) := by
  classical
  have hn : Ps.toFinset.Nonempty := by
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil Ps ne
    exact ⟨p,List.mem_toFinset.mpr hp⟩
  obtain ⟨P,hP,largest⟩ := Finset.exists_max_image Ps.toFinset (fun p => xe h c0 X s EL (im p e)) hn
  have hp := List.mem_toFinset.mp hP
  obtain ⟨ρ,comm,faces,edges⟩ := aut P hp
  obtain ⟨C',values⟩ := C.sym h comm faces edges (stable P hp)
  refine ⟨ρ,P,hp,comm,faces,values,C',?_⟩
  intro Q hQ
  obtain ⟨_,_,_,qedges⟩ := aut Q hQ
  obtain ⟨U,hU,eq⟩ := closed P hp Q hQ
  rw [values _ (qedges e he).1, values e he, eq]
  exact largest U (List.mem_toFinset.mpr hU)

/-- At the root of the tree the best of all admissible numberings is chosen. -/
theorem root_into {Ps : List ℕ} {e : ℕ} {Es : List ℕ}
    (he : e < EL.length) (aut : ∀ P ∈ Ps, AutQ h F EL P)
    (stable : ∀ P ∈ Ps, Lines.Pair.stab (rootQ EL.length) P EL.length = true)
    (tree : ∀ X s, SepL c0 X → Cfg h c0 F EL (rootQ EL.length) X s →
      MaxAt h c0 EL Ps e X s → ∃ Z ∈ Es, ∃ s', Cfg h c0 F EL Z X s') :
    Into h c0 F EL (rootQ EL.length) Es := by
  classical
  intro X s sep C
  let L := Finset.univ.filter fun q => Cfg h c0 F EL (rootQ EL.length) X q
  have hs : s ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,C⟩
  obtain ⟨q,hq,largest⟩ := Finset.exists_max_image L (fun q => xe h c0 X q EL e) ⟨s,hs⟩
  have k := (Finset.mem_filter.mp hq).2
  apply tree X q sep k
  intro P hp
  obtain ⟨ρ,comm,faces,edges⟩ := aut P hp
  obtain ⟨k',values⟩ := k.sym h comm faces edges (stable P hp)
  rw [← values e he]
  exact largest _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k'⟩)

/-- The upper field 3072 denotes an absent upper bound. Endpoints are closed. -/
theorem strict_exit {Ps : List ℕ} {e Z P : ℕ} {X : Fin n → V} {s : Equiv.Perm (Fin N)}
    (he : e < EL.length) (hp : P ∈ Ps) (hi : im P e < EL.length)
    (finite : fld Z e / 4096 ≠ 3072)
    (lt : fld Z e / 4096 < fld Z (im P e) % 4096)
    (C : Cfg h c0 F EL Z X s) (K : MaxAt h c0 EL Ps e X s) : False := by
  obtain ⟨_,_,_,_,_,B⟩ := C
  have lower := (B _ hi).1
  have upper := (B _ he).2.resolve_left finite
  have q := K P hp
  have gap : ((fld Z e / 4096 : ℕ) : ℝ) < ((fld Z (im P e) % 4096 : ℕ) : ℝ) := by exact_mod_cast lt
  linarith

end Rows.Symmetry
noncomputable section
namespace Rows.Symmetry
open Tammes Tammes.CertK Tammes.CertK.Row Lines Lines.Pair Hull27
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (nth)
variable {n N : ℕ} [NeZero N] (h : N = n+n) {c0 : ℝ} {F : ℕ} {EL : List (ℕ × ℕ)}
variable {X : Fin n → V}

private theorem lower_image {f cut : ℕ} {x y : ℝ}
    (hy : InF f y) (hx : InF (low f cut) x) (le : y ≤ x) : InF (low f cut) y := by
  have a : low f cut % 4096 = f % 4096 := by show (f % 4096 + 4096 * cut) % 4096 = _; omega
  refine ⟨?_,?_⟩
  · rw [a]; exact hy.1
  · rcases hx.2 with t | t
    · exact .inl t
    · exact .inr (le_trans (by linarith) t)

/-- Apply the low bound to every listed image without changing the numbering. -/
private theorem put_all {Z e r : ℕ} {AU : List (ℕ × ℕ)} {s : Equiv.Perm (Fin N)} {k : ℕ → Bool}
    (hr : r < 16777216)
    (bounds : ∀ p ∈ AU, Pair.stab Z p.2 EL.length = true → InF r (xe h c0 X s EL (im p.2 e))) :
    ∀ J W, putA Z e r EL.length AU.length AU k J W = true → BoxQ h c0 EL W X s →
      ∃ V, k V = true ∧ BoxQ h c0 EL V X s
  | [],W,q,B => ⟨W,q,B⟩
  | j::js,W,q,B => by
    obtain ⟨hj,q⟩ := and2_iff.mp q
    rw [fast_force] at q
    obtain ⟨hs,q⟩ := and2_iff.mp q
    rw [fast_force] at q
    have mem := nth_mem (z := (0,0)) (Nat.le_of_ble_eq_true hj : j < AU.length)
    exact put_all hr bounds js _ q (B.put h hr (bounds _ mem hs))

/-- `Goal` is the statement that one of the last boxes contains the configuration. -/
theorem runMax_sound {one : Rq → ℕ → Bool} {leaf : ℕ → Bool → ℕ → Bool} {e : ℕ} {AU : List (ℕ × ℕ)} {Goal : Prop}
    (one_ok : ∀ C Z s0, one C (salt Z s0) = true → ∀ s, ¬ Cfg h c0 F EL Z X s)
    (aut : ∀ p ∈ AU, AutQ h F EL p.2)
    (leaf_ok : ∀ i on Z, leaf i on Z = true → ∀ s, Cfg h c0 F EL Z X s →
      (on = true → MaxAt h c0 EL (AU.map Prod.snd) e X s) → Goal) :
    ∀ t on Z, runMax one leaf e EL.length AU t on Z = true → ∀ s,
      Cfg h c0 F EL Z X s → (on = true → MaxAt h c0 EL (AU.map Prod.snd) e X s) → Goal
  | .X C,_,Z,q,s,K,_ => absurd K (one_ok C Z _ q s)
  | .L i,on,Z,q,s,K,ord => by
    unfold runMax at q
    split at q
    · exact leaf_ok _ _ _ q s K ord
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at q
      obtain ⟨⟨⟨⟨hon,hj⟩,he⟩,hf⟩,gap⟩ := q
      have mem := nth_mem (z := (0,0)) hj
      obtain ⟨_,_,_,edge⟩ := aut _ mem
      exact False.elim (strict_exit h he (List.mem_map_of_mem (f := Prod.snd) mem) (edge e he).1 hf gap K (ord hon))
  | .S i sg cut J a o,on,Z,q,s,K,ord => by
    simp only [runMax,Bool.and_eq_true,decide_eq_true_eq] at q
    obtain ⟨⟨⟨hc,hi⟩,qa⟩,qo⟩ := q
    let f := fld Z i
    let A := if sg = 1 then high f cut else low f cut
    let O := if sg = 1 then low f cut else high f cut
    have hf := CertK.fld_lt Z i
    have ha : A < 16777216 := by dsimp [A]; split <;> first | exact high_lt hf hc | exact low_lt hc
    have ho : O < 16777216 := by dsimp [O]; split <;> first | exact high_lt hf hc | exact low_lt hc
    have both : ∀ x : ℝ, InF f x → ¬ InF O x → InF A x := by
      intro x hx hn
      rcases inF_split hc hx with l | u <;> by_cases sg1 : sg=1 <;> simp_all [A,O]
    let keep := on && (J.isEmpty || decide (sg=1 ∧ i=e))
    have goA : ∀ s', Cfg h c0 F EL Z X s' → ¬ InF O (xe h c0 X s' EL i) →
        (keep=true → MaxAt h c0 EL (AU.map Prod.snd) e X s') → Goal := by
      intro u K' bad ord'
      obtain ⟨T,R,g,S,Sh,B⟩ := K'
      exact runMax_sound one_ok aut leaf_ok a keep _ qa u ⟨T,R,g,S,Sh,B.put h ha (both _ (B i hi) bad)⟩ ord'
    have goO : ∀ W, runMax one leaf e EL.length AU o on W = true → BoxQ h c0 EL W X s → Goal := by
      intro W ok B
      obtain ⟨T,R,g,S,Sh,_⟩ := K
      exact runMax_sound one_ok aut leaf_ok o on W ok s ⟨T,R,g,S,Sh,B⟩ ord
    have B := K.choose_spec.choose_spec.choose_spec.2.2
    by_cases inside : InF O (xe h c0 X s EL i)
    · have BW := B.put h ho inside
      cases J with
      | nil => exact goO _ qo BW
      | cons j js =>
        by_cases useMax : on=true ∧ sg=1 ∧ i=e
        · obtain ⟨hon,hs,rfl⟩ := useMax
          have allB : ∀ p ∈ AU, Pair.stab Z p.2 EL.length = true → InF O (xe h c0 X s EL (im p.2 i)) := by
            intro p hp st
            obtain ⟨_,_,_,edge⟩ := aut p hp
            have orig := B _ (edge i hi).1
            rw [stab_spec st i hi] at orig
            have le := ord hon _ (List.mem_map_of_mem (f := Prod.snd) hp)
            simpa [O,hs] using lower_image orig (show InF (low f cut) _ from (by simpa [O,hs] using inside)) le
          obtain ⟨W,hw,b⟩ := put_all h ho allB (j::js) _ qo BW
          exact goO W hw b
        · rcases putA_spec h rfl aut hi ho K (j::js) _ qo BW with ⟨W,hw,b⟩ | ⟨u,Ku,bad⟩
          · exact goO W hw b
          · apply goA u Ku bad
            intro badKeep
            exact False.elim (useMax (by simpa [keep,Bool.and_eq_true] using badKeep))
    · exact goA s K inside (fun hk => ord (by simp only [keep, Bool.and_eq_true] at hk; exact hk.1))

end Rows.Symmetry
noncomputable section
namespace Rows.Symmetry
open Tammes Tammes.CertK Tammes.CertK.Row Lines Lines.Pair Hull27
open Tammes.CertK.Blk (nth)
variable {n N : ℕ} [NeZero N] (h : N = n+n) {c0 : ℝ} {F : ℕ} {EL : List (ℕ × ℕ)}
def inEntry (c0 : ℝ) (F : ℕ) (EL : List (ℕ × ℕ)) (Ps : List ℕ) (e : ℕ)
    (X : Fin n → V) (E : Entry) (s : Equiv.Perm (Fin N)) : Prop :=
  Cfg h c0 F EL E.1 X s ∧ (E.2 = true → MaxAt h c0 EL Ps e X s)

theorem chain_sound {one : Rq → ℕ → Bool} {e : ℕ} {AU : List (ℕ × ℕ)} {ends l : List Entry}
    (aut : ∀ p ∈ AU, AutQ h F EL p.2)
    (chain : Chain one e EL.length AU ends l) {X : Fin n → V}
    (one_ok : ∀ C Z s0, one C (salt Z s0) = true → ∀ s, ¬ Cfg h c0 F EL Z X s) :
    ∀ q ∈ l, ∀ s, inEntry h c0 F EL (AU.map Prod.snd) e X q s →
      ∃ r ∈ ends, ∃ u, inEntry h c0 F EL (AU.map Prod.snd) e X r u := by
  induction chain with
  | done => exact fun q hq s K => ⟨q,hq,s,K⟩
  | @step l Z on t tail ok ih =>
    intro q hq s K
    rcases List.mem_cons.mp hq with rfl | m
    · apply runMax_sound h one_ok aut _ t on Z ok s K.1 K.2
      intro i active W accepted u C chamber
      simp only [ordinary,Bool.and_eq_true, decide_eq_true_eq] at accepted
      obtain ⟨⟨idx,flag⟩,sub⟩ := accepted
      apply ih _ (nth_mem (z := (0,false)) idx) u
      obtain ⟨T,R,g,S,Sh,B⟩ := C
      refine ⟨⟨T,R,g,S,Sh,fun j hj => subX_spec sub j hj _ (B j hj)⟩,?_⟩
      intro req
      exact chamber (by simpa [req] using flag)
    · exact ih q m s K

/-- The result in the form of `Lines.Pair.Into`. -/
theorem join {one : Rq → ℕ → Bool} {e : ℕ} {AU : List (ℕ × ℕ)} {Es : List ℕ} {l : List Entry}
    (he : e < EL.length) (aut : ∀ p ∈ AU, AutQ h F EL p.2)
    (stable : ∀ P ∈ AU.map Prod.snd, Pair.stab (rootQ EL.length) P EL.length = true)
    (rows : ∀ X, SepL c0 X → ∀ C Z s0, one C (salt Z s0) = true → ∀ s, ¬ Cfg h c0 F EL Z X s)
    (chain : Chain one e EL.length AU (Es.map (fun Z => (Z,false))) l)
    (start : (rootQ EL.length,true) ∈ l) : Into h c0 F EL (rootQ EL.length) Es := by
  apply root_into h he (Ps := AU.map Prod.snd) _ stable
  · intro X s sep K ord
    obtain ⟨r,hr,u,hr'⟩ := chain_sound h aut chain (rows X sep) _ start s ⟨K,fun _ => ord⟩
    obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hr
    exact ⟨Z,hZ,u,hr'.1⟩
  · intro P hp
    obtain ⟨p,hmem,rfl⟩ := List.mem_map.mp hp
    exact aut p hmem

end Rows.Symmetry
noncomputable section
namespace Rows.Symmetry
open Tammes Tammes.CertK Tammes.CertK.Row Lines Lines.Pair Hull27
open Tammes.CertK.Blk (Good)
variable {n N : ℕ} [NeZero N] (h : N = n+n)

/-- The triangulation with its symmetries, and the result of the tree. -/
theorem cert_join {c0 : ℝ} {C : Cq} (M : MapC C) (eqC : C = mkCq n)
    (h0 : 0 ≤ c0) (h1 : c0 < 1) {T : T8} (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L)
    {PT : List (ℕ × ℕ × ℕ)} (path : PathsOK h c0 M.F M.EL PT)
    {e : ℕ} (he : e < M.EL.length)
    (stable : ∀ P ∈ M.AU.map Prod.snd, Pair.stab (rootQ M.EL.length) P M.EL.length = true)
    {Es : List ℕ} {l : List Entry}
    (chain : Chain (one T PT M.P) e M.EL.length M.AU (Es.map (fun Z => (Z,false))) l)
    (start : (rootQ M.EL.length,true) ∈ l) :
    MapQ n M.F M.EL ∧ Into h c0 M.F M.EL (rootQ M.EL.length) Es := by
  obtain ⟨m,ep,aut,_,_⟩ := M.ok h eqC
  refine ⟨m,join h he aut stable ?_ chain start⟩
  intro X sep Rq Z s0 ok s cfg
  obtain ⟨A,R,g,S,Sh,B⟩ := cfg
  exact one_sound h h0 h1 HT m path ep ok sep S Sh B

end Rows.Symmetry
noncomputable section
namespace Rows.Symmetry
open Tammes Tammes.CertK Tammes.CertK.Row Lines Lines.Pair Hull27
open Tammes.CertK.Blk (Good)
variable {n N : ℕ} [NeZero N] (h : N = n+n) {c0 : ℝ} {F : ℕ} {EL : List (ℕ × ℕ)}

/-- A part has local exit numbers. A checked inclusion links its exit entries
(box and bit) to entries already proved, without renumbering its opcodes. -/
inductive Modules (one : Rq → ℕ → Bool) (e E : ℕ) (AU : List (ℕ × ℕ)) (ends : List Entry) : List Entry → Prop
  | base : Modules one e E AU ends ends
  | add {known exits starts : List Entry} {start : Entry}
      (previous : Modules one e E AU ends known)
      (part : Chain one e E AU exits starts)
      (root : start ∈ starts) (linked : ∀ q ∈ exits, q ∈ known) :
      Modules one e E AU ends (start::known)

  | endMem {q} (hq : q ∈ ends) : Modules one e E AU ends [q]
  | graft {exits starts : List Entry} {start : Entry}
      (part : Chain one e E AU exits starts) (root : start ∈ starts)
      (next : ∀ q ∈ exits, Modules one e E AU ends [q]) :
      Modules one e E AU ends [start]

theorem modules_sound {one : Rq → ℕ → Bool} {AU : List (ℕ × ℕ)} {e : ℕ} {l ends : List Entry}
    (aut : ∀ p ∈ AU, AutQ h F EL p.2)
    (mods : Modules one e EL.length AU ends l) {X : Fin n → V}
    (rows : ∀ C Z s0, one C (salt Z s0) = true → ∀ s, ¬ Cfg h c0 F EL Z X s) :
    ∀ q ∈ l, ∀ s, inEntry h c0 F EL (AU.map Prod.snd) e X q s →
      ∃ r ∈ ends, ∃ u, inEntry h c0 F EL (AU.map Prod.snd) e X r u := by
  induction mods with
  | base => exact fun q hq s K => ⟨q,hq,s,K⟩
  | add previous part first links ih =>
    intro q hq s K
    rcases List.mem_cons.mp hq with rfl | m
    · obtain ⟨t,ht,u,V⟩ := chain_sound h aut part rows _ first s K
      exact ih t (links t ht) u V
    · exact ih q m s K

  | endMem hq =>
    intro q h s K
    rw [List.mem_singleton.mp h] at K
    exact ⟨_,hq,s,K⟩
  | graft part root next ih =>
    intro q hq s K
    rw [List.mem_singleton.mp hq] at K
    obtain ⟨t,ht,u,V⟩ := chain_sound h aut part rows _ root s K
    exact ih t ht _ (List.mem_singleton_self _) u V

/-- **The result of a tree that is stored in parts.** -/
theorem finish {c0 : ℝ} {C : Cq} (M : MapC C) (eqC : C = mkCq n)
    (h0 : 0 ≤ c0) (h1 : c0 < 1) {T : T8} (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L)
    {PT : List (ℕ × ℕ × ℕ)} (path : PathsOK h c0 M.F M.EL PT)
    {e : ℕ} (he : e < M.EL.length)
    (stable : ∀ P ∈ M.AU.map Prod.snd, Pair.stab (rootQ M.EL.length) P M.EL.length = true)
    {Es : List ℕ} {l : List Entry}
    (mods : Modules (one T PT M.P) e M.EL.length M.AU (Es.map (fun Z => (Z,false))) l)
    (root : (rootQ M.EL.length,true) ∈ l) :
    MapQ n M.F M.EL ∧ Into h c0 M.F M.EL (rootQ M.EL.length) Es := by
  obtain ⟨m,ep,aut,_,_⟩ := M.ok h eqC
  refine ⟨m,root_into h he (Ps := M.AU.map Prod.snd) ?_ stable ?_⟩
  · intro P hp
    obtain ⟨p,hmem,rfl⟩ := List.mem_map.mp hp
    exact aut p hmem
  · intro X s sep K ord
    have rows : ∀ r Z s0, one T PT M.P r (salt Z s0) = true → ∀ u, ¬ Cfg h c0 M.F M.EL Z X u := by
      intro r Z s0 ok u K'
      obtain ⟨A,R,g,S,Sh,B⟩ := K'
      exact one_sound h h0 h1 HT m path ep ok sep S Sh B
    obtain ⟨t,ht,u,V⟩ := modules_sound h aut mods rows _ root s ⟨K,fun _ => ord⟩
    obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp ht
    exact ⟨Z,hZ,u,V.1⟩

end Rows.Symmetry
#print axioms Rows.Symmetry.finish
