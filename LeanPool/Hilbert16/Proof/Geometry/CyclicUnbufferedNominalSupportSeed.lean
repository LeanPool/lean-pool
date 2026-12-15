/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.UnbufferedNominalSupportSeed
public import LeanPool.Hilbert16.Proof.Geometry.CyclicReferenceSupports
public import LeanPool.Hilbert16.Proof.Geometry.CyclicNominalCornerSupports
public import LeanPool.Hilbert16.Proof.Geometry.NominalCornerSupportTubes

/-! # The remaining nominal chart, recutting and regular-tube construction

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
Reserving the initial section patch is handled separately by compactness.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Construct the nominal charts, recut reference supports and complete regular edge tubes.

Source: §2.4, lines 253–280, the omitted cyclic neighborhood construction.
DAG: G11B_CyclicUnbufferedNominalSupportSeed.

Proof: Transport the parameter and state spaces to the finite real coordinate spaces used
by parameter_saddle_charts. The exact vertex_jet and hostSaddleConnections supply fixed
equilibria and positive eigenvalue rates. The uniqueness clause for these rates identifies
the ratio of the factorized rates with perturbedRatio. Apply the invariant-axis confinement
clauses to sufficiently late/early tails of the nominal complete incident edge trajectories.
They identify the axes with the two incident edges. Reflect each coordinate if needed so its
positive ray points toward its incident half-edge. The corner's inner quadrant is then the
positive quadrant: the given inward sections select the same component of the complement
of the two axes, and the source corner chart identifies this component with the domain.

Choose positive face coordinates u and v sufficiently small that the open triple-size box
lies in the chart, the closed double-size box avoids every fixed section and nonincident
contour piece, and the face centers lie on the incident edge tails deeper than the old cuts.
These choices are possible by chart continuity and finite compact separation from each
vertex. A double-size box stays disjoint from other corner boxes by first choosing disjoint
vertex neighborhoods. Continuity of the inverse chart along the edge tails places the new
face centers in the old local balls, and gives their spatial cut parameters. The shortened
corner tails remain in those balls. Enlarge each old corridor by open neighborhoods of the
compact extra regular edge segment between the old and new cuts. That segment avoids its
equilibrium and the section; nonvanishing persists on it on a smaller parameter neighborhood.
Inclusion of the old corridors retains all existing half-orbit witnesses and time windows.
Only parameters are restricted in the old local data, so physical sections and hit functions
are retained literally.

Parametrize each complete nominal regular edge by its actual field time, setting time zero
at the fixed section. Strict orientation gives finite negative and positive times for the
outgoing and incoming cuts. Choose a slightly larger compact time interval within the open
edge, avoiding both saddles. Apply embeddedRegularTube to the original transverse section
and this interval; transport the augmented chart back to Parameters × Plane. This gives one
full tube for each edge, including the last edge, with strict margins past both cuts. Its
width is positive and smaller than the original section radius. Intersect the finite open
parameter neighborhoods for these tubes, the saddle charts and the recut corridors, and
restrict each augmented tube to the resulting product source. All nominal arc containments
and exact-field derivative identities persist under this restriction.

Take the incoming and outgoing supports to be exactly the closed recut reference arcs,
so their containment in the corresponding nominal tube targets is immediate. Their cyclic
exclusions follow from the reference edge incidence theorem. For corner k take the union
of its two compact incident tails with its nominal closed double-size chart box. Compactness
of the box follows from continuity of the chart on the larger open box. The small vertex
neighborhoods and contour injectivity give corner/corner and nonincident regular/corner
separation. The reference tails and vertices remain contained in the corner supports, and
the nominal box is contained by the union construction. These are precisely all fields of
UnbufferedNominalSupportSeed. No section buffer or perturbed moving-box containment must
be constructed in this theorem; both are supplied by separately proved compactness steps. -/
theorem cyclicUnbufferedNominalSupportSeed {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (reference : ReferenceSupportData D₀)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    Nonempty (UnbufferedNominalSupportSeed D₀) := by
  obtain ⟨G⟩ := cyclicNominalCornerSupports d T hT D₀ reference hinward
  exact G.toUnbuffered hT.le

end Hilbert16.HostCyclicPassage
