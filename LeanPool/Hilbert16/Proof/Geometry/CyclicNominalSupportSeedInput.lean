/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportSeedInput
public import LeanPool.Hilbert16.Proof.Geometry.CyclicReferenceSupports
public import LeanPool.Hilbert16.Proof.Geometry.CyclicUnbufferedNominalSupportSeed
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportSeedBuffer

/-! # Analytic seed for cyclic nominal supports

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
This is the remaining analytic construction. Corner interior margins are supplied by
NominalSupportSeedInput.toSeed.
Uniform moving-box containment is subsequently supplied by NominalSupportSeed.toPreparation.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Construct nominal saddle charts, recut reference branches, full regular tubes,
and separated compact supports with nominal closed-box containment.

Source: §2.4, lines 253–280, omitted cyclic neighborhood construction.
DAG: G11B_CyclicNominalSupportSeedInput.

Proof: Apply parameter_saddle_charts to the exact parameterField after transporting
its parameter and state spaces through fixed continuous linear equivalences. The
vertex_jet identity gives the fixed equilibria for all parameters, and
hostSaddleConnections gives the positive stable and unstable eigenvalues and their
ratio. Uniqueness of the positive rates identifies A(0)/B(0) with perturbedRatio.
The chart's characterization of invariant axes, applied to the complete incident
edge trajectories, identifies its nominal axes with those edges. Choose each axis
sign toward the incident half-edge. The positive quadrant then lies in the interior
sector of the source contour. Choose positive u,v so the open 3u,3v box is in the
chart source and its nominal closed 2u,2v image avoids the fixed sections and all
nonincident contour pieces. Make these choices small enough that the axis points
(u,0),(0,v) occur closer to the vertex than the original cuts and inside the original
local balls. They define the new incoming and outgoing cut parameters.

Enlarge the old regular corridors by open neighborhoods of the extra compact edge
segments between the old and new cuts. These segments avoid the saddles and the
section, so exact-field regularity persists there after parameter restriction.
The old corridors and local balls remain included, retaining the original half-orbit
witnesses, time windows, branch labels, hit coordinates and signed sections. The
shorter reference tails remain in the original local balls. The new host data
therefore satisfy all reference-arc clauses and have the old section positions.

Parametrize each complete nominal edge with time zero at its original section.
Injectivity and the complete-connection image identify finite negative and positive
cut times. Choose a slightly larger finite time interval whose endpoints still lie
strictly on the open edge. Apply embeddedRegularTube to this trajectory and the
original transverse section, then transport the resulting augmented chart back to
the original parameter and Plane spaces. Restrict its width below the old section
radius. Its nominal target contains both closed regular halves, including the cut
points; one tube is used for the entire distinguished last edge as for every other
edge. Intersect the finitely many parameter neighborhoods and restrict all charts,
fields and tubes, preserving zero and the nominal target containments.

Apply referenceSupportData to the recut data. Use its incoming and outgoing closed
arcs as the regular compact supports. Adjoin each nominal closed 2u,2v chart box to
its corner reference tails. These finite compact corner cores avoid one another,
every nonincident regular support, and the last section origin by the small chart
choices and contour injectivity. Continuity of the last section gives a positive
closed patch avoiding these corner cores and all nonincident regular supports.
Choose its radius below the last tube width and the old section radius. Use the
corner cores themselves as the compact corner supports: the nominal closed chart
boxes lie in them by the union construction. Keep the regular supports as the
closed reference arcs, so they stay in their nominal tube targets. Every required
support separation follows from the small chart choices and referenceSupportData.
The corner cores need not contain the nominal boxes in their interiors; this is
supplied later by the proved NominalSupportSeedInput.toSeed.

Only parameter restrictions have been made to the signed sections and their hit
coordinates. Keep them literally unchanged. No containment of moving boxes is
needed here: NominalSupportSeed.toPreparation supplies it by finite compactness.
No perturbed passage, uniform transition radius or return chain is assumed. -/
theorem cyclicNominalSupportSeedInput {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (reference : ReferenceSupportData D₀)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    Nonempty (NominalSupportSeedInput D₀) := by
  obtain ⟨G⟩ := cyclicUnbufferedNominalSupportSeed d T hT D₀ reference hinward
  exact G.toSeedInput

end Hilbert16.HostCyclicPassage
