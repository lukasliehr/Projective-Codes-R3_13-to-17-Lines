import L13.Goal
import L13.Jn3
import L13.Jn4
import L13.Jn5
import L13.GenL
import L13.Classes
import L13.Facts
import Lines.CertPairEnd

/-! # 13 lines: the search

`search`: a triangulation of the hull of 13 lines with coherence at most `c0` is the one of the best configuration or one of the maps of L13/GenL.lean. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L13.Gen
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
variable {T : Atlas 26} {Y : Fin 26 → V} {R g : Fin 26 → Fin 26 → ℝ}


theorem al {P : List ℕ → Prop} {a : List ℕ} {l : List (List ℕ)} (p : P a) (q : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := List.forall_mem_cons.mpr ⟨p, q⟩
/-- every class -/
theorem each (H : IsHullA (tau h26) T c0 Y R g) (s : Sep c0 Y) (K : Known T) : ∀ l ∈ Cl.keep, Deg T 3 l → Goal T :=
  al (fun D => Jn5.fam H s K ⟨0x706, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x10507, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x20308, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x1000408, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x30109, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x1010209, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x100000309, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x102000a, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x200010a, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x10001010a, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x80401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x1060501, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x2040601, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x100050601, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x3020701, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x101030701, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10000040701, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4000801, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102010801, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x200020801, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10001020801, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201000901, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x90202, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x1070302, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x2050402, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x100060402, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x3030502, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x101040502, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10000050502, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4010602, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102020602, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x200030602, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10001030602, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x103000702, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201010702, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0xa0003, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x1080103, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x2060203, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x100070203, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x3040303, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x101050303, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10000060303, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4020403, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102030403, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x200040403, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10001040403, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x5000503, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x103010503, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201020503, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x202000603, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x2070004, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x100080004, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x3050104, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x101060104, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10000070104, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4030204, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102040204, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x200050204, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x5010304, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x103020304, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201030304, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x104000404, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x202010404, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4040005, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102050005, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x200060005, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x5020105, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x103030105, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201040105, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x6000205, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x104010205, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x6010006, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x104020006, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x105000106, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x9030001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x107040001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x205050001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10006050001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x303060001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10104060001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x1000005060001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x401070001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10202070001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x20003070001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x1000103070001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10300080001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x20101080001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0xa010101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x108020101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x206030101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10007030101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x304040101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10105040101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x1000006040101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x402050101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10203050101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x20004050101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x1000104050101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x500060101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10301060101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x20102060101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x20200070101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x109000201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x207010201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10008010201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x305020201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10106020201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x1000007020201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x403030201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10204030201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x20005030201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x501040201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10302040201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x20103040201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10400050201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x306000301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10107000301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x404010301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10205010301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x20006010301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x502020301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10303020301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x20104020301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x600030301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10401030301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x503000401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10304000401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x601010401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10402010401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0xb000002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x109010002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x207020002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10008020002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x305030002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10106030002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x403040002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10204040002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x501050002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x208000102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10009000102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x306010102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10107010102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x404020102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam H s K ⟨0x10205020102, by decide +kernel, D.isClass (by decide)⟩) <|
  fun _ m => absurd m (List.not_mem_nil)

/-- the reference triangulation `L13.half` as a numeral -/
def G : ℕ := 4191926678937848119859093344599036125858359372159620554893191782620043412470404383635330466428466220837592785624069665547547123904
theorem G_half : triQ 26 13 G = half := by decide +kernel
theorem faces_eq : full h26 (triQ 26 13 G) = faces := by rw [G_half]; rfl
theorem iso : isoQ 13 GenL.win G GenL.V GenL.W = true := by decide +kernel

theorem shown (H : IsHullA (tau h26) T c0 Y R g) {F G V W : ℕ} (e : isoQ 13 F G V W = true) {f : List (Triple 26)} (hf : full h26 (triQ 26 13 G) = f) {σ : Equiv.Perm (Fin 26)} (a : Comm h26 σ)
    (b : Shows T σ (full h26 (triQ 26 13 F))) : ∃ σ, Comm h26 σ ∧ (Shows T σ f ∨ Shows T.flip σ f) := by
  obtain ⟨ρ, c, _, m1, m2⟩ := isoQ_sound h26 e
  refine ⟨ρ.symm.trans σ, c.symm.trans a, ?_⟩
  rw [← hf]
  exact Tammes.CertK.Shows.iso H.toIsHull.reg b (by rw [full_len, full_len]) (Or.inl ⟨by simpa using m2, by simpa using m1⟩)

/-- **The search**: every hull of 13 lines with coherence at most `c0` has the triangulation of the best configuration or one of the others. -/
theorem search : SSearchL h26 c0 Known (faces :: GenL.left.map fun F => full h26 (triQ 26 13 F)) := by
  intro X T R g hX H K
  have s := hX.lift h26 (by linarith [c0_nonneg])
  obtain ⟨l, m, D⟩ := classes H s
  obtain ⟨F, hF, σ, a, b⟩ := each H s K l m D
  rcases hF with e | hF
  · subst e
    obtain ⟨σ, a, b⟩ := shown H iso faces_eq a b
    exact ⟨faces, by simp, σ, a, b⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨F, hF, rfl⟩), σ, a, Or.inl b⟩
end L13.Gen
end
#print axioms L13.Gen.search
