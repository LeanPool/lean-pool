/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportCore
public import LeanPool.Hilbert16.Proof.Geometry.CyclicReferenceSupports
public import LeanPool.Hilbert16.Proof.Geometry.CyclicNominalSupportPreparation

/-! # Buffered cyclic charts and regular tubes

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
The finite compact enlargement is performed separately after this construction.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Construct the cyclic charts, recut branches, regular tubes and separated compact
cores, before making the reference arcs interior to their supports.

Source: §2.4, lines 253–280, expanded omitted neighborhood construction.
DAG: G11B_CyclicNominalSupportCore.

Proof: Apply parameter_saddle_charts to the exact parameterField using fixed linear
coordinates on its parameter and plane spaces. The vertex jet and host saddle
connections give the fixed equilibria, opposite eigenvalues and prescribed forward
ratio. Invariant-manifold uniqueness identifies the nominal axes with the incident
edges. Choose the axis signs toward those edges; their positive quadrant is the
interior sector. Choose u,v small enough that the 3u,3v box is in the chart source,
and that the nominal closed 2u,2v box misses the fixed sections and all nonincident
contour portions. The axis face centers give cuts closer to each vertex than the
original cuts. Enlarge each regular corridor by the added closed edge segment
inside its local ball, and adjust its finite travel window; these segments are
compact, regular and avoid the original section. Shrink the parameter neighborhood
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

Finally choose positive section radii below the tube widths and, on the last edge,
below the reserved patch radius. Smoothness and zero base values of both hit
coordinates give one smaller open parameter neighborhood where the hits stay in
these radii. Restrict each SignedSection and its actual branch routes to these
smaller intervals; absence of other hits is inherited by section inclusion. Keep
parametrizations, coordinate functions and section positions literally unchanged.
Intersect all finitely many parameter neighborhoods and restrict smoothness, field,
chart and tube clauses to it. These choices supply all NominalSupportCore fields.
The subsequent compact enlargement, proved separately, supplies arc interior margins.
No perturbed passage, uniform transition radius or return chain is used here. -/
theorem cyclicNominalSupportCore {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (reference : ReferenceSupportData D₀)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    Nonempty (NominalSupportCore D₀) := by
  obtain ⟨G⟩ := cyclicNominalSupportPreparation d T hT D₀ reference hinward
  exact G.toCore (fun k ↦ ⟨(hhits k).1.continuousOn, (hhits k).2.continuousOn⟩)

end Hilbert16.HostCyclicPassage
