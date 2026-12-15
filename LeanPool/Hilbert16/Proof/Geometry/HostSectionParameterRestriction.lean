/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps

/-! # Restricting host section data to a smaller parameter neighborhood

Source: §2.4, lines 269–280; cyclic support construction step 10.
All sections, coordinates, branch labels, corridors and cuts are retained literally.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
variable {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)} {S : SignedSection}

/-- Restrict a certified branch route without changing any of its geometric data.
Source: §2.4, finite parameter-neighborhood intersection. -/
def BranchRoute.restrictParameters (B : BranchRoute U V Ω S)
    (W : Set Q) (hW : W ⊆ U) : BranchRoute W V Ω S where
  equilibrium := B.equilibrium
  radius := B.radius
  radius_pos := B.radius_pos
  ray := B.ray
  rate := B.rate
  corridor := B.corridor
  corridor_compact := B.corridor_compact
  timeMin := B.timeMin
  timeMax := B.timeMax
  timeMin_pos := B.timeMin_pos
  timeMin_lt_max := B.timeMin_lt_max
  equilibrium_smooth := B.equilibrium_smooth.mono hW
  ray_continuous := B.ray_continuous.mono hW
  rate_continuous := B.rate_continuous.mono hW
  equilibrium_zero := fun q hq ↦ B.equilibrium_zero q (hW hq)
  ball_in_domain := fun q hq ↦ B.ball_in_domain q (hW hq)
  ball_avoids_section := fun q hq ↦ B.ball_avoids_section q (hW hq)
  ray_unit := fun q hq ↦ B.ray_unit q (hW hq)
  eigenvector := fun q hq ↦ B.eigenvector q (hW hq)
  opposite_eigenvalue := fun q hq ↦ B.opposite_eigenvalue q (hW hq)
  corridor_in_domain := fun q hq ↦ B.corridor_in_domain q (hW hq)
  corridor_regular := fun q hq ↦ B.corridor_regular q (hW hq)

/-- Restrict the parameters of local gap data, retaining both certified hit functions.
Source: §2.4, finite parameter-neighborhood intersection. -/
def LocalData.restrictParameters (D : LocalData U V) (W : Set Q)
    (hW : IsOpen W) (h0 : (0 : Q) ∈ W) (hsub : W ⊆ U) : LocalData W V where
  parameters_open := hW
  zero_mem := h0
  domain := D.domain
  domain_open := D.domain_open
  field_smooth := D.field_smooth
  crossSection := D.crossSection
  unstableCoordinate := D.unstableCoordinate
  stableCoordinate := D.stableCoordinate
  unstable_zero := D.unstable_zero
  stable_zero := D.stable_zero
  section_in_domain := fun q hq ↦ D.section_in_domain q (hsub hq)
  transverse := fun q hq ↦ D.transverse q (hsub hq)
  outgoing_rate_pos := fun q hq ↦ D.outgoing_rate_pos q (hsub hq)
  incoming_rate_neg := fun q hq ↦ D.incoming_rate_neg q (hsub hq)
  unstable_hit := fun q hq ↦ D.unstable_hit q (hsub hq)
  stable_hit := fun q hq ↦ D.stable_hit q (hsub hq)
  outgoing := D.outgoing.restrictParameters W hsub
  incoming := D.incoming.restrictParameters W hsub

end Hilbert16.SeparatrixGap

namespace Hilbert16.HostSectionGaps
open HostSourceFamily

/-- Restrict host data to an open neighborhood of zero. Sections, cuts, hit coordinates,
and their actual half-orbit witnesses are unchanged. Source: §2.4, construction step 10. -/
def Data.restrictParameters {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : Data d T) (W : Set (Parameters s)) (hW : IsOpen W)
    (h0 : (0 : Parameters s) ∈ W) (hsub : W ⊆ D.parameters) : Data d T where
  parameters := W
  localData := fun k ↦ (D.localData k).restrictParameters W hW h0 hsub
  sectionPosition := D.sectionPosition
  sectionPosition_mem := D.sectionPosition_mem
  section_origin := D.section_origin
  outgoingCut := D.outgoingCut
  outgoingCut_mem := D.outgoingCut_mem
  incomingCut := D.incomingCut
  incomingCut_mem := D.incomingCut_mem
  outgoing_local_arc := D.outgoing_local_arc
  incoming_local_arc := D.incoming_local_arc
  outgoing_corridor_arc := D.outgoing_corridor_arc
  incoming_corridor_arc := D.incoming_corridor_arc
  outgoing_endpoint := fun k p hp ↦ D.outgoing_endpoint k p (hsub hp)
  incoming_endpoint := fun k p hp ↦ D.incoming_endpoint k p (hsub hp)
  outgoing_direction := fun k p hp ↦ D.outgoing_direction k p (hsub hp)
  incoming_direction := fun k p hp ↦ D.incoming_direction k p (hsub hp)

end Hilbert16.HostSectionGaps
