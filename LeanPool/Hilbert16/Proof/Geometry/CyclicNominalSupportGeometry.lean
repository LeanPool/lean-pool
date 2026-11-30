/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Geometry.CyclicReferenceSupports
public import LeanPool.Hilbert16.Proof.Geometry.CyclicNominalSupportCore
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportEnlargement

/-! # Geometric preparation of the cyclic source neighborhoods

Source: §2.4, lines 253–280. This separates geometric preparation from the existence
of actual perturbed passages. The additional interior margins are essential: containment
of the reference arcs in closed supports alone would not confine nearby paths.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily

/-- Construct buffered charts and regular tubes with compact support margins.

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11B_CyclicNominalSupportGeometry. This is an expansion of the geometric part
of the source's omitted neighborhood construction, not an additional host hypothesis.

Proof:
1. Apply parameter_saddle_charts to the exact source field, transported through fixed
continuous linear equivalences for its parameter and plane spaces. The vertex jet and
hostSaddleConnections give its fixed equilibria and the positive stable/unstable rates.
Use uniqueness of these rates to identify their quotient with perturbedRatio. Choose
axis signs so the positive quadrant is the contour's interior sector. The nominal
axis branches agree with the incident source edges by invariant-manifold uniqueness.
2. Choose positive u,v with the open 3u,3v box inside the chart source. Shrink these
numbers so the closed 2u,2v box misses all nonincident compact contour portions and the
fixed section origins. Its face centers define new cuts strictly before/after the fixed
section, on the same source branches. Keep the existing normalized local branch routes:
choose the cuts deeper in their local balls, so each added regular piece still lies in
the ball-or-corridor union. Reapply referenceSupportData to these recut source data.
3. Parametrize each complete regular edge orbit with time zero at its fixed section.
The two cuts have finite times of opposite signs. Buffer the time interval past both
cuts, away from the equilibria. Apply embeddedRegularTube to the original transverse
section on this interval. Transport its augmented chart back to Plane. Retain one
chart per entire truncated edge, including both halves of the distinguished last edge.
Its open nominal target contains both closed regular arcs, with endpoint margins.
4. Choose a closed initial section patch of positive radius inside the last tube and
avoiding every nonincident reference support and closed corner box. Such a patch exists
by compactness, the reference separations and continuity of the section at its origin.
Keep its radius below the original section radius and retain a still smaller section.
5. Thicken the finitely many compact reference arcs and closed corner boxes slightly,
inside their allowed open domains, while preserving the six nonincidence exclusions
and the patch exclusions. Choose the regular thickenings inside the nominal tube
slices. Compactness and strict separation give positive margins; in Euclidean space
small closed metric thickenings are compact. Put the entire closed regular arcs in
their support interiors, including both endpoints, and put each closed corner box in
the interior of its corner support. Incident pieces may overlap in collars.
6. Joint chart continuity on each compact box and compact-product neighborhoods give
one open parameter neighborhood of zero on which all moving closed boxes remain in
the fixed corner supports. Restrict the tubes on the parameter factor. Their nominal
target containments persist. Define the sector as the positive 2u,2v quadrant image;
it is open and avoids the vertex by chart injectivity. Choose arbitrary open containing
neighborhoods for the supports. They need not be separated.
7. Choose retained section radii below the tube widths, and the last radius below the
reserved patch radius. Smoothness of the supplied hit coordinates and their zero base
values allows a further parameter restriction keeping every hit inside the retained
section. Restrict LocalData, retaining its functions, labels and branch witnesses;
shortening a section preserves the no-other-hit conditions. Intersect the finite open
parameter neighborhoods. Restrict all smoothness and ODE clauses to this intersection.
The cuts, sections, boxes, supports and tubes now satisfy every displayed field.
No actual perturbed passage, uniform input radius or full cyclic chain is used.
-/
theorem cyclicNominalSupportGeometry {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (reference : ReferenceSupportData D₀)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    Nonempty (NominalSupportGeometry D₀) := by
  obtain ⟨G⟩ := cyclicNominalSupportCore d T hT D₀ reference hhits hinward
  exact G.enlarge

end Hilbert16.HostCyclicPassage
