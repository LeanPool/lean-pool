/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportPreparation
public import LeanPool.Hilbert16.Proof.Geometry.CyclicReferenceSupports
public import LeanPool.Hilbert16.Proof.Geometry.CyclicNominalSupportSeed
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportSeedPreparation

/-! # Analytic geometry before final section shrinking

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
This is the remaining analytic preparation obligation. Final section restriction is
proved separately in NominalSupportPreparation.toCore.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Construct the analytic and compact geometry before the final physical-section restriction.

Source: §2.4, lines 253–280, expanded omitted neighborhood construction.
DAG: G11B_CyclicNominalSupportPreparation.

Proof: Apply parameter_saddle_charts to the exact parameterField using fixed linear
coordinates on its parameter and plane spaces. The vertex jet and host saddle
connections give the fixed equilibria, opposite eigenvalues and prescribed forward
ratio. Invariant-manifold uniqueness identifies the nominal axes with the incident
edges. Choose the axis signs toward those edges; their positive quadrant is the
interior sector. Choose u,v small enough that the 3u,3v box is in the chart source,
and that the nominal closed 2u,2v box misses the fixed sections and all nonincident
contour portions. The axis face centers give cuts closer to each vertex than the
original cuts. Enlarge each regular corridor by the added closed edge segment
inside its local ball; these segments are compact, regular and avoid the original
section. Shrink the parameter neighborhood
so the adjusted branch routes retain their actual hit witnesses and their labels.

Time-parametrize each full truncated nominal edge with zero at the original section.
Choose finite negative and positive times for its cuts and buffer them away from the
equilibria. Apply embeddedRegularTube to the original section, transporting the
augmented chart back to Plane. Its nominal open target contains both closed regular
arcs, including their cut endpoints, and the tube width is smaller than the original
section radius. Use referenceSupportData on the recut data. Compact separation and
continuity of the last section give a positive closed initial patch avoiding all
corner boxes and nonincident pieces, of radius less than the last tube width.

For each corner choose a small closed thickening of its nominal closed chart box
and reference tails. Choose it disjoint from every nonincident regular arc, other
corner core and the reserved section patch. The regular cores are the closed arcs
and lie in their nominal tube targets. Joint chart continuity and compactness of
its closed coordinate box give a parameter neighborhood on which all moving boxes
stay in these fixed corner cores. Keep arbitrary open containing neighborhoods;
the positive chart quadrant is open by the chart homeomorphism, contained in its
corner neighborhood, and excludes the vertex by injectivity.

Keep the supplied signed sections and their coordinate functions at this stage.
The recut branch routes retain the old local balls and their actual half-orbit
witnesses: enlarge each corridor by its added nominal compact segment. This segment
is away from the equilibria, so regularity holds on a smaller parameter neighborhood.
The old corridor remains included, so its original trajectory and time window remain
valid. Restrict LocalData only on the common open parameter neighborhood, retaining
all labels, hit coordinates, section positions and parametrizations literally.
Intersect all finitely many parameter neighborhoods and restrict smoothness, field,
chart and tube clauses to it. The retained physical sections need not yet fit inside
the tube widths. NominalSupportPreparation.toCore performs that final step using
continuity of the hit coordinates, without changing any spatial geometry.
No perturbed passage, uniform transition radius or return chain is used here. -/
theorem cyclicNominalSupportPreparation {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (reference : ReferenceSupportData D₀)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    Nonempty (NominalSupportPreparation D₀) := by
  obtain ⟨G⟩ := cyclicNominalSupportSeed d T hT D₀ reference hinward
  exact G.toPreparation

end Hilbert16.HostCyclicPassage
