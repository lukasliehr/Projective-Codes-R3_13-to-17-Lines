import L15.Gen0_6_9_0_0E
import L15.Gen0_7_7_1_0E
import L15.Gen0_8_5_2_0E
import L15.Gen0_8_6_0_1E
import L15.Gen0_9_3_3_0E
import L15.Gen0_9_4_1_1E
import L15.Gen0_10_1_4_0E
import L15.Gen1_4_10_0_0E
import L15.Gen1_5_8_1_0E
import L15.Gen1_6_6_2_0E
import L15.Gen1_6_7_0_1E
import L15.Gen1_7_4_3_0E
import L15.Gen1_7_5_1_1E
import L15.Gen1_8_2_4_0E
import L15.Gen1_9_0_5_0E
import L15.Gen2_2_11_0_0E
import L15.Gen2_3_9_1_0E
import L15.Gen2_4_7_2_0E
import L15.Gen2_4_8_0_1E
import L15.Gen2_5_5_3_0E
import L15.Gen2_5_6_1_1E
import L15.Gen2_6_3_4_0E
import L15.Gen2_7_1_5_0E
import L15.Gen3_0_12_0_0E
import L15.Gen3_1_10_1_0E
import L15.Gen3_2_8_2_0E
import L15.Gen3_2_9_0_1E
import L15.Gen3_3_6_3_0E
import L15.Gen3_3_7_1_1E
import L15.Gen3_4_4_4_0E
import L15.Gen3_5_2_5_0E
import L15.Gen4_0_9_2_0E
import L15.Gen4_0_10_0_1E
import L15.Gen4_1_7_3_0E
import L15.Gen4_2_5_4_0E
import L15.Classes

/-! # 15 lines: the search

`search`: a triangulation of the hull of 15 lines with coherence at most `c0` is the one of the best configuration or one of the maps of L15/GenL.lean. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L15.Gen
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
variable {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ}

/-- the reference triangulation `L15.half` as a numeral -/
def G : ℕ := 8530600039706129239371200275222103179165009281918991660562630497882829734594765279534492557645982995626227564915695013237889803879021137701375779545152
theorem G_half : triQ 30 15 G = half := by decide +kernel
theorem faces_eq : full h30 (triQ 30 15 G) = faces := by rw [G_half]; rfl
theorem iso : isoQ 15 GenL.win G GenL.V GenL.W = true := by decide +kernel

/-- **The search**: every hull of 15 lines with coherence at most `c0` has the triangulation `faces` of the best configuration or one of the others. -/
theorem search : SSearchL h30 c0 Known (faces :: GenL.left.map fun F => full h30 (triQ 30 15 F)) := by
  intro X T R g hX H K
  have s := hX.lift h30 (by linarith [c0_nonneg])
  have q : Goal T := by
    rcases classes H s with k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k
    · exact c0_6_9_0_0 H s K k
    · exact c0_7_7_1_0 H s K k
    · exact c0_8_5_2_0 H s K k
    · exact c0_8_6_0_1 H s K k
    · exact c0_9_3_3_0 H s K k
    · exact c0_9_4_1_1 H s K k
    · exact c0_10_1_4_0 H s K k
    · exact c1_4_10_0_0 H s K k
    · exact c1_5_8_1_0 H s K k
    · exact c1_6_6_2_0 H s K k
    · exact c1_6_7_0_1 H s K k
    · exact c1_7_4_3_0 H s K k
    · exact c1_7_5_1_1 H s K k
    · exact c1_8_2_4_0 H s K k
    · exact c1_9_0_5_0 H s K k
    · exact c2_2_11_0_0 H s K k
    · exact c2_3_9_1_0 H s K k
    · exact c2_4_7_2_0 H s K k
    · exact c2_4_8_0_1 H s K k
    · exact c2_5_5_3_0 H s K k
    · exact c2_5_6_1_1 H s K k
    · exact c2_6_3_4_0 H s K k
    · exact c2_7_1_5_0 H s K k
    · exact c3_0_12_0_0 H s K k
    · exact c3_1_10_1_0 H s K k
    · exact c3_2_8_2_0 H s K k
    · exact c3_2_9_0_1 H s K k
    · exact c3_3_6_3_0 H s K k
    · exact c3_3_7_1_1 H s K k
    · exact c3_4_4_4_0 H s K k
    · exact c3_5_2_5_0 H s K k
    · exact c4_0_9_2_0 H s K k
    · exact c4_0_10_0_1 H s K k
    · exact c4_1_7_3_0 H s K k
    · exact c4_2_5_4_0 H s K k
  obtain ⟨F, hF, σ, a, b⟩ := q
  rcases List.mem_cons.mp hF with e | hF
  · subst e
    obtain ⟨ρ, c, _, m1, m2⟩ := isoQ_sound h30 iso
    refine ⟨faces, List.mem_cons_self .., ρ.symm.trans σ, c.symm.trans a, ?_⟩
    rw [← faces_eq]
    exact Tammes.CertK.Shows.iso H.toIsHull.reg b (by rw [full_len, full_len]) (Or.inl ⟨by simpa using m2, by simpa using m1⟩)
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨F, hF, rfl⟩), σ, a, Or.inl b⟩
end L15.Gen
end
#print axioms L15.Gen.search
