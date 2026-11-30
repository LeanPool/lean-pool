/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles
public import LeanPool.Hilbert16.Proof.Geometry.Perturbations
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Proof.Geometry.SectionGapRegularity
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import Mathlib.Topology.Compactness.Compact
public import LeanPool.Hilbert16.Proof.Geometry.CyclicNeighborhoodConstruction
public import LeanPool.Hilbert16.Topology.TimeCoordinateSection

/-!
# Separated cyclic neighborhoods for the actual source host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 253–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G11B_SeparatedCyclicNeighborhoods`.

The fixed neighborhoods are the existing `HostCyclicPassage.Neighborhoods`. The actual
corner and regular coordinates are Mathlib open partial homeomorphisms, with smooth
inverses and equations for the specified source field. No alternate section, trajectory,
return predicate or global flow is defined. The local transition strip is nonempty;
existence of an entire circuit is not part of this theorem.

The cyclic order is incoming k, corner k, outgoing k, incoming (next k). The six
closure-disjointness clauses list exactly the different nonadjacent pairs. Adjacent
neighborhoods overlap at their cuts, including the last-edge section. A fixed open
neighborhood containing that section cannot itself consist of strictly positive or
negative flow times: the time signs belong to the departing and arriving orbit portions.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16.HostCyclicPassage

open HostSourceFamily
open Hilbert16Target (Plane)

/-- Separated fixed neighborhoods, genuine corner rectangles and common regular tubes
for the specified source family, with whole-section avoidance for contained trajectories.

Source: §2.4, lines 253–280; DAG `G11B_SeparatedCyclicNeighborhoods`.
This expands the first-return neighborhood argument omitted in the manuscript, using
its corrected stable-to-unstable corner passage. The hypotheses are the same source
section data, smooth branch coordinates and inward sign convention used by
`firstReturnTube`; no first-hit or separated-neighborhood premise is assumed.

The returned `D` restricts the supplied parameter domain and section radii. Its positions,
parametrizations, inverse coordinates and both branch-coordinate functions agree with
`D₀`. Auxiliary cuts and route witnesses may be chosen again on the same branches.
The edge `last s` is literally the initial and final section. A closed radius-`buffer`
patch of the original parametrization strictly contains the retained open section.

For corner k, `H k p` maps saddle coordinates to the frozen target plane. It is defined
on the open box B k with half-widths 3u,3v. The closed positive box C k with half-widths
2u,2v lies in the fixed corner neighborhood. The sector is its open positive quadrant;
actual passage faces are u and v, strictly inside this sector. Positive speeds A,B give
the exact conjugacy u'=-u*A, v'=v*B and the prescribed forward ratio at the origin.
The nominal face centers are the source incoming/outgoing cut points. The nominal
positive sector lies in the original interior, fixing the selected half-branches.

For each edge e, `tube e` is one augmented, parameter-preserving smooth coordinate chart
with coordinates (time, section-coordinate). Its source is a product with fixed finite
time bounds and a transverse radius larger than the retained section. Its image contains
BOTH fixed regular neighborhoods for every retained parameter. The differential equation
and time-zero identity refer to the actual source field and original section. Consequently
any contained solution has time coordinate increasing at speed one. The final clauses
state this identity and the two whole-section avoidance implications explicitly.

`R` supplies actual local transitions on a common positive strip in these neighborhoods.
Its entry and exit witnesses are on the specified moving corner faces, and its entire
corner portion lies in the smaller positive rectangle with side lengths u and v.
It asserts no positivity of outputs, no invariant small input interval and no full chain.
The last avoidance clauses quantify over arbitrary integral curves, not only `R.path`.
All bounds may depend on the fixed finite T and nominal positive saddle ratios.

Proof (the eleven steps of the DAG):

1. G01, G03 and G05 give the finite embedded oriented contour and complete regular
   reference edge orbits of the same field. The chosen sections and branch labels are
   those of G11_SectionGapRegularity. Use the original last-edge section at both ends.
   Mark compact incoming, corner and outgoing reference portions in cyclic order.
   Nonadjacent portions are disjoint; adjacent cuts and collars may overlap.

2. Identify the parameter product with a finite real coordinate space by a fixed
   continuous linear equivalence, and identify Plane with real pairs. Apply G09A to
   the conjugated source field and transport its charts back through those fixed
   equivalences. G05 supplies smoothness and the fixed saddles; its positive rates
   identify the prescribed forward ratio. Select the interior quadrant. Choose positive
   u,v with a larger open box of half-widths 3u,3v inside the chart domain and uniformly
   positive speeds A,B there. The box C is compact and strictly inside that domain.
   The faces u=u_k and v=v_k give cuts on the incoming and outgoing half-branches.
   At p=0 these cut points lie on the correct reference edges. Their axes are the
   stable and unstable branches; the positive quadrant maps into the source interior.
   Shrink the boxes to avoid the compact nonincident contour pieces. Add their closed
   images to the corner supports, retaining only overlaps with incident regular pieces.

3. Translate each complete regular reference orbit to time zero at its fixed section.
   Its two cuts have finite times of opposite sign. Add finite time buffers beyond
   both cuts, still away from the saddle endpoints. G11A_EmbeddedRegularTube gives
   an augmented smooth tube and inverse based at this fixed section. One tube covers
   both halves of each truncated edge, particularly the initial and final halves of
   the last edge. No infinite saddle flight interval enters this construction.

4. The augmented tube image is open and contains {0} times the compact regular core.
   C08_CompactProductNeighborhood gives a common parameter neighborhood and a FIXED
   open spatial neighborhood of this core inside every retained tube image. This
   uniform set containment, not just continuity of a selected trajectory, is what
   permits arbitrary contained integral curves in the final avoidance conclusions.

5. The union of the middle compact supports avoids the initial section's reference
   point. Choose a small closed section patch inside its open complement, and strictly
   inside the tube's transverse radius and the old section domain. Keep a still
   smaller open section. Every point of the whole closed patch has tube time zero.

6. Apply G11B_FiniteCompactSeparation to the compact supports, with the nonadjacent
   pairs as the conflict relation. For each regular piece, its allowed open set is
   inside the common tube domain from step 4. The closed section patch is an obstacle
   for every corner and nonincident regular piece. The resulting fixed neighborhoods
   have the six displayed closure exclusions and avoid the patch where required.
   Adjacent shared cuts lie in open overlap collars. Choose the auxiliary source cuts
   and route witnesses compatibly; the old section functions and actual hits remain.

7. Joint continuity of H on the WHOLE compact box C and C08 gives uniform containment
   of H_p(C) in its fixed corner neighborhood. The same restriction keeps the slightly
   larger chart domain and positive speeds. This works for unbounded corner flight
   times, because it controls a compact coordinate image. On the positive sector
   the two coordinates are monotone, and the corrected Dulac passage stays in C.

8. G09E_LocalPassage gives the actual regular transports to and from the moving
   corner faces. Use slightly enlarged compact reference flight intervals. Smooth
   dependence, C08 and continuity of the hit times confine the entire regular paths
   and their perturbed seam points to the chosen neighborhoods and overlap collars.
   The prescribed local crossing windows and ODE uniqueness identify these transports
   with the source local passage germs, rather than any later global crossing.

9. On a compact parameter ball strictly inside all domains, positive ratios have a
   common lower bound. G09 bounds corner outputs by a constant times t^nu_min for
   small positive t. They enter the outgoing regular domains uniformly. Incoming
   transport vanishes at the moving stable center and has positive slope. Smooth
   branch hits approach the fixed section origins as p tends to zero. Reserve a
   margin in each restricted physical section, shrink parameters, and take a finite
   minimum of input radii. Compose the three actual local paths to obtain R on
   D.parameters times (0,epsilon). This yields finite local passages, not a complete
   cyclic chain. An output may be negative or larger than the next input bound.

10. In each regular tube the coordinate vector field is (1,0). Applying its smooth
    inverse to any contained integral curve gives time(theta(t))=theta(0)+t and a
    constant transverse coordinate. The entire retained section is the time-zero
    slice. An initial section point therefore has positive time afterwards; a
    terminal section point has negative time beforehand. These identities exclude
    all earlier hits, even at another transverse coordinate, including the seam
    endpoints of the regular pieces. Middle seams also avoid the larger patch
    because they lie in corner overlap collars.

11. Intersect the finite parameter neighborhoods, retaining an open neighborhood of
    zero. Restrict LocalData and shorten radii while keeping both smooth hit functions
    and their values. Continuity keeps all selected hits in the shorter intervals;
    no-other-hit conditions persist when the section is shortened. The finite tuple
    of neighborhoods, charts, tube bounds and input bounds satisfies the conclusion.
    No global flow, full-chain existence, periodicity or uniform saddle time is used.
-/
theorem separatedCyclicNeighborhoods {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
      (ε buffer : ℝ) (R : TransitionMaps D N)
      (H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
      (u v speed : Edge s → ℝ)
      (A B : Edge s → Parameters s → (ℝ × ℝ) → ℝ)
      (tube : Edge s → OpenPartialHomeomorph
        (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
      (lo hi width : Edge s → ℝ),
      let box := fun k ↦ Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)
      let closedBox := fun k ↦ Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)
      let quadrant := fun k ↦ Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k)
      let initialPatch := (D.localData (last s)).crossSection.parametrization ''
        Icc (-buffer) buffer
      D.parameters ⊆ D₀.parameters ∧ IsOpen D.parameters ∧ (0 : Parameters s) ∈ D.parameters ∧
      D.sectionPosition = D₀.sectionPosition ∧
      (∀ k, (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
        (D.localData k).crossSection.parametrization =
          (D₀.localData k).crossSection.parametrization ∧
        (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
        ∀ p ∈ D.parameters,
          (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
          (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p) ∧
      0 < ε ∧ 0 < buffer ∧
      (D.localData (last s)).crossSection.radius < buffer ∧
      buffer < width (last s) ∧
      (∀ k, (D.localData k).crossSection.radius < width k ∧
        width k < (D₀.localData k).crossSection.radius) ∧
      (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.corner k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.incoming l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.outgoing l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.incoming k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ l → Disjoint (closure (N.outgoing k)) (closure (N.corner l))) ∧
      (∀ k l, k ≠ ChebyshevGeometry.next l →
        Disjoint (closure (N.incoming k)) (closure (N.outgoing l))) ∧
      (∀ k, Disjoint (closure (N.corner k)) initialPatch) ∧
      (∀ k, k ≠ ChebyshevGeometry.next (last s) →
        Disjoint (closure (N.incoming k)) initialPatch) ∧
      (∀ k, k ≠ last s → Disjoint (closure (N.outgoing k)) initialPatch) ∧
      (∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters, box k ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' closedBox k ⊆ N.corner k ∧
          N.sector p k = H k p '' quadrant k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H k z.1).symm z.2)
          {z | z.1 ∈ D.parameters ∧ z.2 ∈ H k z.1 '' box k} ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        (∀ p ∈ D.parameters,
          A k p 0 / B k p 0 = perturbedRatio d p.2 k ∧
          ∀ z ∈ box k, speed k ≤ A k p z ∧ speed k ≤ B k p z ∧
            fderiv ℝ (H k p) z (-z.1 * A k p z, z.2 * B k p z) =
              parameterField d T p (H k p z)) ∧
        H k 0 (u k, 0) =
          HostSectionGaps.edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        H k 0 (0, v k) = HostSectionGaps.edgePoint d k (D.outgoingCut k) ∧
        (finTwoArrowEquiv ℝ) '' (H k 0 '' quadrant k) ⊆ ChebyshevData.domain s) ∧
      (∀ k, ∀ p ∈ D.parameters, ∀ x ∈ Ioo (0 : ℝ) ε,
        ∃ entry exit a b : ℝ,
          0 < entry ∧ entry < exit ∧ exit < R.flight k p x ∧
          a ∈ Ioo (0 : ℝ) (v k) ∧ b ∈ Ioo (0 : ℝ) (u k) ∧
          R.path k p x entry = H k p (u k, a) ∧
          R.path k p x exit = H k p (b, v k) ∧
          (∀ t ∈ Icc 0 entry, R.path k p x t ∈ N.incoming k) ∧
          (∀ t ∈ Icc entry exit,
            R.path k p x t ∈ H k p '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
          (∀ t ∈ Icc exit (R.flight k p x), R.path k p x t ∈ N.outgoing k)) ∧
      (∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) ⊆
          (tube e).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)) ∧
      (∀ e, ∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) →
        ∀ t ∈ Icc 0 L,
          ((tube e).symm (p, path t)).2.1 = ((tube e).symm (p, path 0)).2.1 + t ∧
          ((tube e).symm (p, path t)).2.2 = ((tube e).symm (p, path 0)).2.2) ∧
      (∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.incoming (ChebyshevGeometry.next (last s))) →
        path 0 ∈ (D.localData (last s)).crossSection.image →
        ∀ t ∈ Ioc 0 L, path t ∉ (D.localData (last s)).crossSection.image) ∧
      (∀ p ∈ D.parameters, ∀ L : ℝ, 0 < L → ∀ path : ℝ → Plane,
        IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L) →
        (∀ t ∈ Icc 0 L, path t ∈ N.outgoing (last s)) →
        path L ∈ (D.localData (last s)).crossSection.image →
        ∀ t ∈ Ico 0 L, path t ∉ (D.localData (last s)).crossSection.image) := by
  obtain ⟨D, N, ε, buffer, R, H, u, v, speed, A, B, tube, lo, hi, width, h⟩ :=
    cyclicNeighborhoodConstruction d T hT D₀ hhits hinward
  dsimp only at h
  rcases h with ⟨hsub, hopen, hzero, hposition, hrestrict, hε, hbuffer, hradius,
    hbufferwidth, hwidth, hdomain, hcorners, hincoming, houtgoing, hincorner, houtcorner,
    hinout, hcornerpatch, hinpatch, houtpatch, hcharts, hpaths, htubes, hclock⟩
  have havoid (p : Parameters s) (hp : p ∈ D.parameters) (L : ℝ) (hL : 0 < L)
      (path : ℝ → Plane)
      (hode : IsIntegralCurveOn path (fun _ ↦ parameterField d T p) (Icc 0 L))
      (hcontained : ∀ t ∈ Icc 0 L,
        path t ∈ N.outgoing (last s) ∪ N.incoming (ChebyshevGeometry.next (last s))) :
      (path 0 ∈ (D.localData (last s)).crossSection.image →
        ∀ t ∈ Ioc 0 L, path t ∉ (D.localData (last s)).crossSection.image) ∧
      (path L ∈ (D.localData (last s)).crossSection.image →
        ∀ t ∈ Ico 0 L, path t ∉ (D.localData (last s)).crossSection.image) := by
    obtain ⟨hlo, hhi, _, hsource, _, _, hparam, _, _, hsection, _⟩ := htubes (last s)
    have hsmall : ∀ r ∈ Ioo (-(D.localData (last s)).crossSection.radius)
        (D.localData (last s)).crossSection.radius,
        r ∈ Ioo (-width (last s)) (width (last s)) := by
      intro r hr
      exact ⟨(neg_lt_neg (hwidth (last s)).1).trans hr.1,
        hr.2.trans (hwidth (last s)).1⟩
    have hsource' : ∀ r ∈ Ioo (-(D.localData (last s)).crossSection.radius)
        (D.localData (last s)).crossSection.radius,
        (p, (0, r)) ∈ (tube (last s)).source := by
      intro r hr
      rw [hsource]
      exact ⟨hp, ⟨hlo, hhi⟩, hsmall r hr⟩
    have hsection' : ∀ r ∈ Ioo (-(D.localData (last s)).crossSection.radius)
        (D.localData (last s)).crossSection.radius,
        tube (last s) (p, (0, r)) =
          (p, (D.localData (last s)).crossSection.parametrization r) := by
      intro r hr
      exact Prod.ext (hparam _ (hsource' r hr)) (hsection p hp r (hsmall r hr))
    exact (tube (last s)).timeCoordinate_section_avoidance p
      (D.localData (last s)).crossSection.parametrization _ hsource' hsection' path L
      (fun t ht ↦ (hclock (last s) p hp L hL path hode hcontained t ht).1)
  refine ⟨D, N, ε, buffer, R, H, u, v, speed, A, B, tube, lo, hi, width, ?_⟩
  dsimp only
  refine ⟨hsub, hopen, hzero, hposition, hrestrict, hε, hbuffer, hradius,
    hbufferwidth, hwidth, hdomain, hcorners, hincoming, houtgoing, hincorner, houtcorner,
    hinout, hcornerpatch, hinpatch, houtpatch, hcharts, hpaths, htubes, hclock, ?_, ?_⟩
  · intro p hp L hL path hode hcontained hstart
    exact (havoid p hp L hL path hode (fun t ht ↦ Or.inr (hcontained t ht))).1 hstart
  · intro p hp L hL path hode hcontained hend
    exact (havoid p hp L hL path hode (fun t ht ↦ Or.inl (hcontained t ht))).2 hend

end Hilbert16.HostCyclicPassage
