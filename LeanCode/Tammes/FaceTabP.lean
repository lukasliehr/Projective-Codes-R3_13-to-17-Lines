module

public import Tammes.FaceTabK

/-! # The nodes of a table in parts (Init only) -/

@[expose] public noncomputable section
namespace Tammes.FaceK
/-- the nodes of the rows `l`, the levels `k0, k0 + 1, ...` -/
def nodesFrom (G : Par) (eu : Z) (l : List Nat) (k0 : Nat) : Bool :=
  cpow eu 3 ⟨1152921504606846976, 0, 0⟩ fun e3 => cpow ⟨eu.c, Int.neg eu.s, eu.e⟩ G.m ⟨1152921504606846976, 0, 0⟩ fun em =>
  cpow em k0 ⟨576460752303423488, 998459311558907193, 3⟩ fun z => cpow e3 k0 ⟨1152921504606846976, 0, 0⟩ fun d => rows G em e3 l k0 z d
end Tammes.FaceK
