/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap

/-! # Enlargement of regular separatrix corridors

Source: §2.4, lines 269–280, the recutting step of the cyclic neighborhood construction.
The field is globally smooth in the application to polynomial source hosts.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
variable {U : Set Q} {V : Q → Plane → Plane}

/-- Enlarge a compact regular corridor in the full field domain, retaining the saddle,
local ball, ray, rates and time window. Source: §2.4, nominal recutting.
The larger corridor is supplied with its compactness and nonvanishing proof. -/
def BranchRoute.enlargeCorridor {Ω : Set (Q × Plane)} {S : SignedSection}
    (B : BranchRoute U V Ω S) (K : Set Plane) (hK : IsCompact K)
    (hregular : ∀ q ∈ U, ∀ z ∈ K, V q z ≠ 0) : BranchRoute U V univ S where
  equilibrium := B.equilibrium
  equilibrium_smooth := B.equilibrium_smooth
  equilibrium_zero := B.equilibrium_zero
  radius := B.radius
  radius_pos := B.radius_pos
  ball_in_domain := fun _ _ _ _ ↦ mem_univ _
  ball_avoids_section := B.ball_avoids_section
  ray := B.ray
  ray_continuous := B.ray_continuous
  ray_unit := B.ray_unit
  rate := B.rate
  rate_continuous := B.rate_continuous
  eigenvector := B.eigenvector
  opposite_eigenvalue := B.opposite_eigenvalue
  corridor := K
  corridor_compact := hK
  corridor_in_domain := fun _ _ _ _ ↦ mem_univ _
  corridor_regular := hregular
  timeMin := B.timeMin
  timeMax := B.timeMax
  timeMin_pos := B.timeMin_pos
  timeMin_lt_max := B.timeMin_lt_max

/-- Enlarge both corridors without changing the section or either total hit coordinate.

Source: §2.4, lines 269–280; DAG: D_SeparatrixCorridorEnlargement.
Proof: use the full domain of the globally smooth field. Each old actual half-orbit,
travel time, asymptotic ray, local-ball condition and no-other-hit condition is retained.
Its finite corridor segment lies in the enlarged corridor by the supplied inclusion.
Thus the original coordinates still have actual ODE witnesses at every parameter. -/
def LocalData.enlargeCorridors (D : LocalData U V)
    (hV : ContDiff ℝ ∞ (fun z : Q × Plane ↦ V z.1 z.2))
    (Ko Ki : Set Plane) (hKo : IsCompact Ko) (hKi : IsCompact Ki)
    (ho : D.outgoing.corridor ⊆ Ko) (hi : D.incoming.corridor ⊆ Ki)
    (hro : ∀ q ∈ U, ∀ z ∈ Ko, V q z ≠ 0)
    (hri : ∀ q ∈ U, ∀ z ∈ Ki, V q z ≠ 0) : LocalData U V where
  parameters_open := D.parameters_open
  zero_mem := D.zero_mem
  domain := univ
  domain_open := isOpen_univ
  field_smooth := hV.contDiffOn
  crossSection := D.crossSection
  section_in_domain := fun _ _ _ _ ↦ mem_univ _
  transverse := D.transverse
  outgoing := D.outgoing.enlargeCorridor Ko hKo hro
  incoming := D.incoming.enlargeCorridor Ki hKi hri
  outgoing_rate_pos := D.outgoing_rate_pos
  incoming_rate_neg := D.incoming_rate_neg
  unstableCoordinate := D.unstableCoordinate
  stableCoordinate := D.stableCoordinate
  unstable_hit := by
    intro q hq
    obtain ⟨hs, t, γ, ht, hγ, hstart, hlim, hray, hball, hcorridor, hnohit⟩ :=
      D.unstable_hit q hq
    exact ⟨hs, t, γ, ht, hγ, hstart, hlim, hray, hball,
      fun u hu ↦ ho (hcorridor u hu), hnohit⟩
  stable_hit := by
    intro q hq
    obtain ⟨hs, t, γ, ht, hγ, hstart, hlim, hray, hball, hcorridor, hnohit⟩ :=
      D.stable_hit q hq
    exact ⟨hs, t, γ, ht, hγ, hstart, hlim, hray, hball,
      fun u hu ↦ hi (hcorridor u hu), hnohit⟩
  unstable_zero := D.unstable_zero
  stable_zero := D.stable_zero

end Hilbert16.SeparatrixGap
