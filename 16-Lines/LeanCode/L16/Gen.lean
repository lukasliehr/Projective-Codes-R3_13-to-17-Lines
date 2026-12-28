import L16.Gen0_10_2_4E
import L16.Gen0_6_10_0E
import L16.Gen0_7_8_1E
import L16.Gen0_8_6_2E
import L16.Gen0_9_4_3E
import L16.Gen1_4_11_0E
import L16.Gen1_5_9_1E
import L16.Gen1_6_7_2E
import L16.Gen1_7_5_3E
import L16.Gen2_2_12_0E
import L16.Gen2_3_10_1E
import L16.Gen2_4_8_2E
import L16.Gen2_5_6_3E
import L16.Gen3_0_13_0E
import L16.Gen3_1_11_1E
import L16.Gen3_2_9_2E
import L16.Classes

/-! # 16 lines: the search

`search`: a triangulation of the hull of 16 lines with coherence at most `c0` is the one of the best configuration or one of the 187 maps of L16/GenL.lean. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L16.Gen
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
variable {T : Atlas 32} {Y : Fin 32 → V} {R g : Fin 32 → Fin 32 → ℝ}

/-- the reference triangulation `L16.half` as a numeral -/
def G : ℕ := 1487699778261249286440784009163692651401677234692402475127193385752682516618438116329417456122199022778862029608532027348712540579744686680955068307694579469033856
theorem G_half : triQ 32 16 G = half := by decide +kernel
theorem faces_eq : full h32 (triQ 32 16 G) = faces := by rw [G_half]; rfl
theorem iso : isoQ 16 GenL.win G GenL.V GenL.W = true := by decide +kernel

/-- **The search**: every hull of 16 lines with coherence at most `c0` has the triangulation `faces` of the best configuration or one of the 187 others. -/
theorem search : SSearchL h32 c0 Known (faces :: GenL.left.map fun F => full h32 (triQ 32 16 F)) := by
  intro X T R g hX H K
  have s := hX.lift h32 (by linarith [c0_nonneg])
  have q : Goal T := by
    rcases classes H s with k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k
    · exact c0_10_2_4 H s K k
    · exact c0_6_10_0 H s K k
    · exact c0_7_8_1 H s K k
    · exact c0_8_6_2 H s K k
    · exact c0_9_4_3 H s K k
    · exact c1_4_11_0 H s K k
    · exact c1_5_9_1 H s K k
    · exact c1_6_7_2 H s K k
    · exact c1_7_5_3 H s K k
    · exact c2_2_12_0 H s K k
    · exact c2_3_10_1 H s K k
    · exact c2_4_8_2 H s K k
    · exact c2_5_6_3 H s K k
    · exact c3_0_13_0 H s K k
    · exact c3_1_11_1 H s K k
    · exact c3_2_9_2 H s K k
  obtain ⟨F, hF, σ, a, b⟩ := q
  rcases List.mem_cons.mp hF with e | hF
  · subst e
    obtain ⟨ρ, c, _, m1, m2⟩ := isoQ_sound h32 iso
    refine ⟨faces, List.mem_cons_self .., ρ.symm.trans σ, c.symm.trans a, ?_⟩
    rw [← faces_eq]
    exact Tammes.CertK.Shows.iso H.toIsHull.reg b (by rw [full_len, full_len]) (Or.inl ⟨by simpa using m2, by simpa using m1⟩)
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨F, hF, rfl⟩), σ, a, Or.inl b⟩
end L16.Gen
end
#print axioms L16.Gen.search
