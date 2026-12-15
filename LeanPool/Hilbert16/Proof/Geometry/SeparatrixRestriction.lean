/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap

/-! Restriction of the actual section data to a smaller parameter neighborhood.
Source: §2.3, lines 232–250; DAG node G05_SeparatrixRestriction. -/

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
variable {U W : Set Q} {V : Q → Plane → Plane}

/-- Restrict only the parameter hypotheses of a branch route. All geometric data stay
the same. Source: finite common-neighborhood choice in §2.3. -/
def BranchRoute.restrict {Ω : Set (Q × Plane)} {S : SignedSection}
    (B : BranchRoute W V Ω S) (hUW : U ⊆ W) : BranchRoute U V Ω S where
  equilibrium := B.equilibrium
  equilibrium_smooth := B.equilibrium_smooth.mono hUW
  equilibrium_zero := fun q hq ↦ B.equilibrium_zero q (hUW hq)
  radius := B.radius
  radius_pos := B.radius_pos
  ball_in_domain := fun q hq ↦ B.ball_in_domain q (hUW hq)
  ball_avoids_section := fun q hq ↦ B.ball_avoids_section q (hUW hq)
  ray := B.ray
  ray_continuous := B.ray_continuous.mono hUW
  ray_unit := fun q hq ↦ B.ray_unit q (hUW hq)
  rate := B.rate
  rate_continuous := B.rate_continuous.mono hUW
  eigenvector := fun q hq ↦ B.eigenvector q (hUW hq)
  opposite_eigenvalue := fun q hq ↦ B.opposite_eigenvalue q (hUW hq)
  corridor := B.corridor
  corridor_compact := B.corridor_compact
  corridor_in_domain := fun q hq ↦ B.corridor_in_domain q (hUW hq)
  corridor_regular := fun q hq ↦ B.corridor_regular q (hUW hq)
  timeMin := B.timeMin
  timeMax := B.timeMax
  timeMin_pos := B.timeMin_pos
  timeMin_lt_max := B.timeMin_lt_max

/-- Restrict a certified local gap to an open subneighborhood of zero, retaining its
section, total coordinate functions and all actual orbit witnesses. Source: §2.3.
The hit predicates depend only on the retained data, so their proofs restrict directly. -/
def LocalData.restrict (D : LocalData W V) (hUW : U ⊆ W) (hU : IsOpen U)
    (hzero : (0 : Q) ∈ U) : LocalData U V where
  parameters_open := hU
  zero_mem := hzero
  domain := D.domain
  domain_open := D.domain_open
  field_smooth := D.field_smooth
  crossSection := D.crossSection
  section_in_domain := fun q hq ↦ D.section_in_domain q (hUW hq)
  transverse := fun q hq ↦ D.transverse q (hUW hq)
  outgoing := D.outgoing.restrict hUW
  incoming := D.incoming.restrict hUW
  outgoing_rate_pos := fun q hq ↦ D.outgoing_rate_pos q (hUW hq)
  incoming_rate_neg := fun q hq ↦ D.incoming_rate_neg q (hUW hq)
  unstableCoordinate := D.unstableCoordinate
  stableCoordinate := D.stableCoordinate
  unstable_hit := fun q hq ↦ D.unstable_hit q (hUW hq)
  stable_hit := fun q hq ↦ D.stable_hit q (hUW hq)
  unstable_zero := D.unstable_zero
  stable_zero := D.stable_zero

end Hilbert16.SeparatrixGap
