import L17.CTab
import L17.Map0
import L17.GenL
import L17.CLeft0
import L17.CLeft1
import L17.CLeft2
import L17.CLeft3
import L17.CLeft4
import L17.CLeft5
import L17.CLeft6
import L17.CLeft7
import L17.CLeft8
import L17.CLeft9
import L17.CLeft10
import L17.CLeft11
import L17.CLeft12
import L17.CLeft13
import L17.CLeft14
import L17.CLeft15
import L17.CLeft16
import L17.CLeft17
import L17.CLeft18
import L17.CLeft19
import L17.CLeft20
import L17.CLeft21
import L17.CLeft22
import L17.CLeft23
import L17.CLeft24
import L17.CLeft25
import L17.CLeft26
import L17.CHard27
import L17.CHard28
import L17.CHard29
import L17.CLeft30
import L17.CLeft31
import L17.CLeft32
import L17.CHard33
import L17.CHard34
import L17.CLeft35
import L17.CHard36
import L17.CHard37
import L17.CLeft38
import L17.CLeft39
import L17.CLeft40
import L17.CLeft41
import L17.CHard42
import L17.CLeft43
import L17.CHard44
import L17.CLeft45
import L17.CLeft46
import L17.CLeft47
import L17.CLeft48
import L17.CLeft49
import L17.CHard50
import L17.CLeft51
import L17.CHard52
import L17.CHard53
import L17.CHard54
import L17.CHard55
import L17.CLeft56
import L17.CHard57
import L17.CHard58
import L17.CLeft59
import L17.CLeft60
import L17.CLeft61
import L17.CLeft62
import L17.CHard63
import L17.CHard64
import L17.CHard65
import L17.CLeft66
import L17.CLeft67
import L17.CLeft68
import L17.CLeft69
import L17.CLeft70
import L17.CLeft71
import L17.CHard72
import L17.CLeft73
import L17.CLeft74
import L17.CHard75
import L17.CHard76
import L17.CHard77
import L17.CLeft78
import L17.CLeft79
import L17.CLeft80
import L17.CLeft81
import L17.CLeft82
import L17.CHard83
import L17.CLeft84
import L17.CHard85
import L17.CLeft86
import L17.CLeft87
import L17.CHard88
import L17.CHard89
import L17.CHard90
import L17.CLeft91

/-! # Exclusion of the complete triangulations in the 17-line search list -/
set_option maxRecDepth 100000
noncomputable section
namespace L17.COut
open Tammes Lines Lines.Pair
theorem codes : GenL.left = CLeft0.certs.map (fun p => p.c.M.F) ++ CLeft1.certs.map (fun p => p.c.M.F) ++ CLeft2.certs.map (fun p => p.c.M.F) ++ CLeft3.certs.map (fun p => p.c.M.F) ++ CLeft4.certs.map (fun p => p.c.M.F) ++ CLeft5.certs.map (fun p => p.c.M.F) ++ CLeft6.certs.map (fun p => p.c.M.F) ++ CLeft7.certs.map (fun p => p.c.M.F) ++ CLeft8.certs.map (fun p => p.c.M.F) ++ CLeft9.certs.map (fun p => p.c.M.F) ++ CLeft10.certs.map (fun p => p.c.M.F) ++ CLeft11.certs.map (fun p => p.c.M.F) ++ CLeft12.certs.map (fun p => p.c.M.F) ++ CLeft13.certs.map (fun p => p.c.M.F) ++ CLeft14.certs.map (fun p => p.c.M.F) ++ CLeft15.certs.map (fun p => p.c.M.F) ++ CLeft16.certs.map (fun p => p.c.M.F) ++ CLeft17.certs.map (fun p => p.c.M.F) ++ CLeft18.certs.map (fun p => p.c.M.F) ++ CLeft19.certs.map (fun p => p.c.M.F) ++ CLeft20.certs.map (fun p => p.c.M.F) ++ CLeft21.certs.map (fun p => p.c.M.F) ++ CLeft22.certs.map (fun p => p.c.M.F) ++ CLeft23.certs.map (fun p => p.c.M.F) ++ CLeft24.certs.map (fun p => p.c.M.F) ++ CLeft25.certs.map (fun p => p.c.M.F) ++ CLeft26.certs.map (fun p => p.c.M.F) ++ CHard27.targets ++ CHard28.targets ++ CHard29.targets ++ CLeft30.certs.map (fun p => p.c.M.F) ++ CLeft31.certs.map (fun p => p.c.M.F) ++ CLeft32.certs.map (fun p => p.c.M.F) ++ CHard33.targets ++ CHard34.targets ++ CLeft35.certs.map (fun p => p.c.M.F) ++ CHard36.targets ++ CHard37.targets ++ CLeft38.certs.map (fun p => p.c.M.F) ++ CLeft39.certs.map (fun p => p.c.M.F) ++ CLeft40.certs.map (fun p => p.c.M.F) ++ CLeft41.certs.map (fun p => p.c.M.F) ++ CHard42.targets ++ CLeft43.certs.map (fun p => p.c.M.F) ++ CHard44.targets ++ CLeft45.certs.map (fun p => p.c.M.F) ++ CLeft46.certs.map (fun p => p.c.M.F) ++ CLeft47.certs.map (fun p => p.c.M.F) ++ CLeft48.certs.map (fun p => p.c.M.F) ++ CLeft49.certs.map (fun p => p.c.M.F) ++ CHard50.targets ++ CLeft51.certs.map (fun p => p.c.M.F) ++ CHard52.targets ++ CHard53.targets ++ CHard54.targets ++ CHard55.targets ++ CLeft56.certs.map (fun p => p.c.M.F) ++ CHard57.targets ++ CHard58.targets ++ CLeft59.certs.map (fun p => p.c.M.F) ++ CLeft60.certs.map (fun p => p.c.M.F) ++ CLeft61.certs.map (fun p => p.c.M.F) ++ CLeft62.certs.map (fun p => p.c.M.F) ++ CHard63.targets ++ CHard64.targets ++ CHard65.targets ++ CLeft66.certs.map (fun p => p.c.M.F) ++ CLeft67.certs.map (fun p => p.c.M.F) ++ CLeft68.certs.map (fun p => p.c.M.F) ++ CLeft69.certs.map (fun p => p.c.M.F) ++ CLeft70.certs.map (fun p => p.c.M.F) ++ CLeft71.certs.map (fun p => p.c.M.F) ++ CHard72.targets ++ CLeft73.certs.map (fun p => p.c.M.F) ++ CLeft74.certs.map (fun p => p.c.M.F) ++ CHard75.targets ++ CHard76.targets ++ CHard77.targets ++ CLeft78.certs.map (fun p => p.c.M.F) ++ CLeft79.certs.map (fun p => p.c.M.F) ++ CLeft80.certs.map (fun p => p.c.M.F) ++ CLeft81.certs.map (fun p => p.c.M.F) ++ CLeft82.certs.map (fun p => p.c.M.F) ++ CHard83.targets ++ CLeft84.certs.map (fun p => p.c.M.F) ++ CHard85.targets ++ CLeft86.certs.map (fun p => p.c.M.F) ++ CLeft87.certs.map (fun p => p.c.M.F) ++ CHard88.targets ++ CHard89.targets ++ CHard90.targets ++ CLeft91.certs.map (fun p => p.c.M.F) := by decide +kernel

theorem all : ∀ F ∈ GenL.left, SOutL V0.h34 c1 (full V0.h34 (triQ 34 17 F)) := fun F hF => by
  rw [codes] at hF
  simp only [List.mem_append, or_assoc] at hF
  rcases hF with hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF | hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard27.out F hF
  · exact CHard28.out F hF
  · exact CHard29.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard33.out F hF
  · exact CHard34.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard36.out F hF
  · exact CHard37.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard42.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard44.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard50.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard52.out F hF
  · exact CHard53.out F hF
  · exact CHard54.out F hF
  · exact CHard55.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard57.out F hF
  · exact CHard58.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard63.out F hF
  · exact CHard64.out F hF
  · exact CHard65.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard72.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard75.out F hF
  · exact CHard76.out F hF
  · exact CHard77.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard83.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard85.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p
  · exact CHard88.out F hF
  · exact CHard89.out F hF
  · exact CHard90.out F hF
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hF
    exact cert_outP V0.h34 p

theorem out : ∀ l ∈ GenL.left.map (fun F => full V0.h34 (triQ 34 17 F)), SOutL V0.h34 c1 l := by
  intro l hl
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hl
  exact all F hF
end L17.COut
#print axioms L17.COut.out
