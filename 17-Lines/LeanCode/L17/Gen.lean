import L17.Goal
import L17.Jn3
import L17.Jn4
import L17.Jn5
import L17.Map0
import L17.Map1
import L17.GenL
import L17.Classes
import L17.Facts
import Lines.CertPairEnd

/-! # 17 lines: the search

`search`: a triangulation of the hull of 17 lines with coherence at most `c0` is the one of the best configuration or one of the maps of L17/GenL.lean. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L17.Gen
open Lines Lines.Gen Lines.Pair Lines.Price Tammes Tammes.Hull27 Tammes.Hull27.Atlas
variable {T : Atlas 34} {Y : Fin 34 → V} {R g : Fin 34 → Fin 34 → ℝ}


theorem al {P : List ℕ → Prop} {a : List ℕ} {l : List (List ℕ)} (p : P a) (q : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := List.forall_mem_cons.mpr ⟨p, q⟩
/-- every class -/
theorem each (H : IsHullA (tau V0.h34) T c0 Y R g) (s : Sep c0 Y) (K : Known T) : ∀ l ∈ Cl.keep, Deg T 3 l → Goal T :=
  al (fun D => Jn5.fam H s K ⟨0xb06, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x10907, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x20708, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x1000808, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x30509, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x1010609, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x100000709, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x4030a, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x102040a, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x200050a, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x10001050a, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x5010b, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x103020b, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x201030b, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x10002030b, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x10100040b, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x104000c, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x202010c, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x10003010c, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x300020c, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn5.fam H s K ⟨0x301000d, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0xc0401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10a0501, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x2080601, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x100090601, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x3060701, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x101070701, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10000080701, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4040801, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102050801, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x200060801, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10001060801, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x5020901, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x103030901, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201040901, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10002040901, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10100050901, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x6000a01, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x104010a01, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x202020a01, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10003020a01, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x300030a01, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x203000b01, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10004000b01, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x301010b01, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0xd0202, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10b0302, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x2090402, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x1000a0402, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x3070502, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x101080502, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10000090502, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4050602, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102060602, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x200070602, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10001070602, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x5030702, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x103040702, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201050702, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10002050702, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x6010802, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x104020802, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x202030802, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10003030802, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x300040802, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x105000902, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x203010902, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0xe0003, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10c0103, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x20a0203, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x1000b0203, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x3080303, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x101090303, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x100000a0303, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4060403, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102070403, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x200080403, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10001080403, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x5040503, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x103050503, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201060503, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10002060503, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x6020603, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x104030603, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x202040603, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10003040603, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x300050603, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x7000703, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x105010703, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x203020703, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x204000803, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x20b0004, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x1000c0004, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x3090104, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x1010a0104, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x100000b0104, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4070204, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102080204, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x200090204, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10001090204, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x5050304, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x103060304, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201070304, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10002070304, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x6030404, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x104040404, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x202050404, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x7010504, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x105020504, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x203030504, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x106000604, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x204010604, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x4080005, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x102090005, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x2000a0005, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x100010a0005, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x5060105, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x103070105, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x201080105, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x10002080105, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x6040205, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x104050205, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x202060205, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x7020305, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x105030305, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x203040305, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x8000405, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x106010405, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x6050006, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x104060006, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x202070006, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x7030106, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x105040106, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x203050106, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x8010206, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x106020206, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x107000306, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x8020007, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x106030007, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn4.fam H s K ⟨0x9000107, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0xd030001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10b040001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x209050001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000a050001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x307060001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10108060001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000009060001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x405070001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10206070001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20007070001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000107070001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x503080001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10304080001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20105080001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000205080001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x601090001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10402090001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20203090001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000303090001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x30004090001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x105000a0001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x203010a0001, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0xe010101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10c020101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20a030101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000b030101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x308040101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10109040101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x100000a040101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x406050101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10207050101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20008050101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000108050101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x504060101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10305060101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20106060101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000206060101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x602070101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10403070101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20204070101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x30005070101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x700080101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10501080101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20302080101, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10d000201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20b010201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000c010201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x309020201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1010a020201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x100000b020201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x407030201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10208030201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20009030201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000109030201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x505040201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10306040201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20107040201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000207040201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x603050201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10404050201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20205050201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x30006050201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x701060201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10502060201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20303060201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10600070201, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x30a000301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1010b000301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x100000c000301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x408010301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10209010301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x2000a010301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x100010a010301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x506020301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10307020301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20108020301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000208020301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x604030301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10405030301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20206030301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x702040301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10503040301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x800050301, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x507000401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10308000401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20109000401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x605010401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10406010401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20207010401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x703020401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10504020401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x801030401, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x704000501, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10505000501, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0xf000002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10d010002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20b020002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000c020002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x309030002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1010a030002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x100000b030002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x407040002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10208040002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20009040002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x505050002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10306050002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20107050002, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x20c000102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1000d000102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x30a010102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1010b010102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x100000c010102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x408020102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x10209020102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x2000a020102, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x409000202, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x1020a000202, by decide +kernel, D.isClass (by decide)⟩) <|
  al (fun D => Jn3.fam (J := Goal) H s K ⟨0x2000b000202, by decide +kernel, D.isClass (by decide)⟩) <|
  fun _ m => absurd m (List.not_mem_nil)

/-- the reference triangulation `L17.V0.half` as a numeral -/
def G0 : ℕ := 120776475546816344919988138776873836049502952200022516052624135442820925130611007538468045285042135680385420295097330190267946612129112175678806306932967197698250903675568256
theorem G0_half : triQ 34 17 G0 = V0.half := by decide +kernel
theorem faces0_eq : full V0.h34 (triQ 34 17 G0) = V0.faces := by rw [G0_half]; rfl
theorem iso0 : isoQ 17 GenL.win0 G0 GenL.V0 GenL.W0 = true := by decide +kernel
/-- the reference triangulation `L17.V1.half` as a numeral -/
def G1 : ℕ := 120776475546816344919988138776873836049502952200022516052624135442820925130611007538467922532821034685308025101465981788801875759920961851481004973600415019689110514272665728
theorem G1_half : triQ 34 17 G1 = V1.half := by decide +kernel
theorem faces1_eq : full V0.h34 (triQ 34 17 G1) = V1.faces := by rw [G1_half]; rfl
theorem iso1 : isoQ 17 GenL.win1 G1 GenL.V1 GenL.W1 = true := by decide +kernel

theorem shown (H : IsHullA (tau V0.h34) T c0 Y R g) {F G V W : ℕ} (e : isoQ 17 F G V W = true) {f : List (Triple 34)} (hf : full V0.h34 (triQ 34 17 G) = f) {σ : Equiv.Perm (Fin 34)} (a : Comm V0.h34 σ)
    (b : Shows T σ (full V0.h34 (triQ 34 17 F))) : ∃ σ, Comm V0.h34 σ ∧ (Shows T σ f ∨ Shows T.flip σ f) := by
  obtain ⟨ρ, c, _, m1, m2⟩ := isoQ_sound V0.h34 e
  refine ⟨ρ.symm.trans σ, c.symm.trans a, ?_⟩
  rw [← hf]
  exact Tammes.CertK.Shows.iso H.toIsHull.reg b (by rw [full_len, full_len]) (Or.inl ⟨by simpa using m2, by simpa using m1⟩)

/-- **The search**: every hull of 17 lines with coherence at most `c0` has the triangulation of the best configuration or one of the others. -/
theorem search : SSearchL V0.h34 c0 Known (V0.faces :: V1.faces :: GenL.left.map fun F => full V0.h34 (triQ 34 17 F)) := by
  intro X T R g hX H K
  have s := hX.lift V0.h34 (by linarith [c0_nonneg])
  obtain ⟨l, m, D⟩ := classes H s
  obtain ⟨F, hF, σ, a, b⟩ := each H s K l m D
  rcases hF with (e | e) | hF
  · subst e
    obtain ⟨σ, a, b⟩ := shown H iso0 faces0_eq a b
    exact ⟨V0.faces, by simp, σ, a, b⟩
  · subst e
    obtain ⟨σ, a, b⟩ := shown H iso1 faces1_eq a b
    exact ⟨V1.faces, by simp, σ, a, b⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨F, hF, rfl⟩)), σ, a, Or.inl b⟩
end L17.Gen
end
#print axioms L17.Gen.search
