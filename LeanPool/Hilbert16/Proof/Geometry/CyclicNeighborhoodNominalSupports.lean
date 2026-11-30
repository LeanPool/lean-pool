/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.CyclicReferenceSupports
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import LeanPool.Hilbert16.Proof.Geometry.CyclicNominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Geometry.SupportedCornerTransition

/-!
# Compact support data for cyclic neighborhoods

Source: §2.4, lines 253–280 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2 items 4–5.
DAG: `G11B_CyclicNeighborhoodNominalSupports`.

This is the remaining analytic and geometric support construction obligation.
The open neighborhoods here need not be separated. The compact supports carry the
separation assertions and contain the reference arcs, closed corner boxes and regular
path pieces. `CompactSupports.separate` performs their final open expansion. The inputs are
  exactly the
source data of `cyclicNeighborhoodConstruction`; the conclusion retains all geometric,
ODE, domain and uniformity conditions except the affine inverse-coordinate law, which
is derived from these data by `OpenPartialHomeomorph.tubeCoordinates_integralCurve`.
No chart data, transition paths or neighborhoods are defined using placeholders.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16.HostCyclicPassage

open HostSourceFamily
open Hilbert16Target (Plane)

/-- Construct the compatible cyclic neighborhoods, saddle charts, local transition
strip and common regular tubes for the specified source family. The conclusion stops
at the physical-time ODE identity for tube slices. The inverse-coordinate evolution
and whole-section avoidance are proved separately from these data.

Source: §2.4, lines 253–280; DAG `G11B_CyclicNeighborhoodNominalSupports`.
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
time bounds and a transverse radius larger than the retained section. At parameter zero its image
contains both compact regular supports. The parent constructs uniform fixed open
  neighborhoods. The differential equation
and time-zero identity refer to the actual source field and original section. Consequently
any contained solution has time coordinate increasing at speed one; the downstream
assembly proves this consequence and derives whole-section avoidance.

`R` supplies actual local transitions on a common positive strip in these neighborhoods.
Its entry and exit witnesses are on the specified moving corner faces, and its entire
corner portion lies in the smaller positive rectangle with side lengths u and v.
It asserts no positivity of outputs, no invariant small input interval and no full chain.
The derived inverse-coordinate law applies to arbitrary integral curves, not only `R.path`.
All bounds may depend on the fixed finite T and nominal positive saddle ratios.

The supplied `reference` is constructed by `referenceSupportData`: it consists of
compact original reference arcs with all six separation relations and a closed initial
section patch avoiding the middle supports. It does not contain moving boxes or paths.
This theorem retains the analytic enlargement obligation explicitly; reference-arc
separation alone cannot establish it. In particular the returned supports need interior
margins, and may differ from `reference.supports` after choosing smaller corner cuts.
When recutting, apply `referenceSupportData` to the recut source data before enlargement.
The closed initial patch may be further shortened, so no original radius is imposed.

Proof (the remaining construction, with the reference steps already formalized):

1. The supplied d.labeling.geometry gives the finite embedded oriented contour.
   G05_HostSaddleConnections gives complete regular reference edge orbits and the
   prescribed saddle ratios for the EXACT field parameterField d T; generic G03
   existential weights must not be substituted for the weights fixed by d. Retain
   the sections and branch labels supplied by D₀. Use the original last-edge section
   at both ends.
   Use `reference.supports` and its six certified separation relations for the original
   cuts. If the smaller boxes require new cuts, reconstruct the reference supports
   with `referenceSupportData` for those cuts. Adjacent cuts and collars may overlap.

2. Identify the parameter product with a finite real coordinate space by a fixed
   continuous linear equivalence, and identify Plane with real pairs. Apply G09A to
   the conjugated source field and transport its charts back through those fixed
   equivalences. The supplied LocalData supplies field smoothness; G05_HostSourceAlgebra
   identifies its fixed saddles and G05_HostSaddleConnections identifies the rates. Those rates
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
   Choose the compact regular supports strictly inside this nominal spatial slice.
   This theorem asserts only their containment at parameter zero. The parent uses
   `finiteCompactTube` to obtain fixed open neighborhoods, restricts the parameter
   domain, and reuses the actual paths below. Thus no uniform spatial tube assertion
   is assumed in this remaining analytic obligation.

5. The supplied reference data (or its recut version) provides a closed initial
   section patch avoiding every middle reference support. Shorten its positive radius
   to be strictly inside the tube transverse domain. Reserve this closed patch when
   enlarging the supports, and keep a still smaller open section. The time-zero
   tube identity covers every point of the closed patch.

6. Retain compact supports inside the common open regular tube domains, with all
   the nonadjacent pairs disjoint and with the closed initial patch excluded except
   at its two incident regular pieces. Include the reference arcs and the closed
   corner boxes. Give each support an arbitrary open neighborhood within its allowed
   domain; no separation of these open neighborhoods is required. In steps 7–9,
   reserve an interior margin inside the compact supports for the moving closed
   corner boxes and regular paths, by initially choosing slightly larger supports.
   Adjacent supports may overlap in compact collars around their shared cuts.
   The finite open-thickening construction is proved separately and is not assumed.

7. Joint continuity of H on the WHOLE compact box C and C08 gives uniform containment
   of H_p(C) in its compact corner support. The same restriction keeps the slightly
   larger chart domain and positive speeds. This works for unbounded corner flight
   times, because it controls a compact coordinate image. On the positive sector
   the two coordinates are monotone, and the corrected Dulac passage stays in C.

8. G09E_LocalPassage gives the actual regular transports to and from the moving
   corner faces. Use slightly enlarged compact reference flight intervals. Smooth
   dependence, C08 and continuity of the hit times confine the entire regular paths
   and their perturbed seam points to the compact supports and overlap collars.
   The prescribed local crossing windows and ODE uniqueness identify these transports
   with the source local passage germs, rather than any later global crossing. Use
   G05_SaddleHalfOrbitComparison on the chosen normalized rays to identify the
   continued chart branches with the certified D₀ branches; finite-time uniqueness
   alone does not supply this asymptotic identification. This identifies their local
   section hits, so the originally supplied coordinate functions can be retained.

9. On a compact parameter ball strictly inside all domains, positive ratios have a
   common lower bound. G09 bounds corner outputs by a constant times t^nu_min for
   small positive t. They enter the outgoing regular domains uniformly. Incoming
   transport vanishes at the moving stable center and has positive slope. Smooth
   branch hits approach the fixed section origins as p tends to zero. Reserve a
   margin in each restricted physical section, shrink parameters, and take a finite
   minimum of input radii. Compose the three actual local paths to obtain R on
   D.parameters times (0,epsilon). This yields finite local passages, not a complete
   cyclic chain. An output may be negative or larger than the next input bound.

10. Intersect the finite parameter neighborhoods, retaining an open neighborhood of
    zero. Restrict LocalData and shorten radii while keeping both smooth hit functions
    and their values. Continuity keeps all selected hits in the shorter intervals;
    no-other-hit conditions persist when the section is shortened. The finite tuple
    of compact supports, open containing neighborhoods, charts, tube bounds and input
    bounds satisfies the conclusion.
    No global flow, full-chain existence, periodicity or uniform saddle time is used.
-/
theorem cyclicNeighborhoodNominalSupports {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (reference : ReferenceSupportData D₀)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
      (ε buffer : ℝ) (R : TransitionMaps D N) (K : CompactSupports D)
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
      (∀ k, K.incoming k ⊆ N.incoming k ∧ K.corner k ⊆ N.corner k ∧
        K.outgoing k ⊆ N.outgoing k) ∧
      (∀ k l, k ≠ l → Disjoint (K.corner k) (K.corner l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l)) ∧
      (∀ k l, k ≠ ChebyshevGeometry.next l →
        Disjoint (K.incoming k) (K.outgoing l)) ∧
      (∀ k, Disjoint (K.corner k) initialPatch) ∧
      (∀ k, k ≠ ChebyshevGeometry.next (last s) →
        Disjoint (K.incoming k) initialPatch) ∧
      (∀ k, k ≠ last s → Disjoint (K.outgoing k) initialPatch) ∧
      (∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters, box k ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' closedBox k ⊆ K.corner k ∧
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
          (∀ t ∈ Icc 0 entry, R.path k p x t ∈ K.incoming k) ∧
          (∀ t ∈ Icc entry exit,
            R.path k p x t ∈ H k p '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
          (∀ t ∈ Icc exit (R.flight k p x), R.path k p x t ∈ K.outgoing k)) ∧
      (∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        (∀ z ∈ K.outgoing e ∪ K.incoming (ChebyshevGeometry.next e),
          ((0 : Parameters s), z) ∈ (tube e).target) ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)) := by
  classical
  obtain ⟨G⟩ := cyclicNominalSupportGeometry d T hT D₀ reference hhits hinward
  choose W radius hW hzero hsub hradius hlocal using
    fun k ↦ supportedCornerTransition hT G hhits hinward k
  let V : Set (Parameters s) := ⋂ k, W k
  have hV : IsOpen V := isOpen_iInter_of_finite hW
  have hVzero : (0 : Parameters s) ∈ V := mem_iInter.mpr hzero
  have hVW (k : Edge s) : V ⊆ W k := fun _ hp ↦ mem_iInter.mp hp k
  have hVD : V ⊆ G.D.parameters := (hVW (last s)).trans (hsub (last s))
  let radii := Finset.univ.image radius
  have hne : radii.Nonempty := ⟨radius (last s), Finset.mem_image.mpr
    ⟨last s, Finset.mem_univ _, rfl⟩⟩
  let ε : ℝ := radii.min' hne
  have hε : 0 < ε := (Finset.lt_min'_iff _ _).mpr (by
    intro r hr
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    exact hradius k)
  have hεle (k : Edge s) : ε ≤ radius k :=
    Finset.min'_le radii _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  let G' := G.restrictParameters V hV hVzero hVD
  have hlocal' (k : Edge s) (z : V ×ˢ Ioo (0 : ℝ) ε) :=
    hlocal k z.val.1 (hVW k z.property.1) z.val.2
      ⟨z.property.2.1, z.property.2.2.trans_le (hεle k)⟩
  choose passage flight path hreal hpaths using hlocal'
  let R : TransitionMaps G'.D G'.N := {
    domain := fun _ ↦ V ×ˢ Ioo (0 : ℝ) ε
    domain_open := fun _ ↦ hV.prod isOpen_Ioo
    passage := fun k p x ↦ if h : (p, x) ∈ V ×ˢ Ioo (0 : ℝ) ε then
      passage k ⟨(p, x), h⟩ else 0
    flight := fun k p x ↦ if h : (p, x) ∈ V ×ˢ Ioo (0 : ℝ) ε then
      flight k ⟨(p, x), h⟩ else 0
    path := fun k p x ↦ if h : (p, x) ∈ V ×ˢ Ioo (0 : ℝ) ε then
      path k ⟨(p, x), h⟩ else fun _ ↦ 0
    realizes := by
      rintro k ⟨p, x⟩ hz
      simp only [dite_eq_left hz]
      exact ⟨hz.1, (hreal k ⟨(p, x), hz⟩).2⟩ }
  refine ⟨G'.D, G'.N, ε, G'.buffer, R, G'.K, G'.H, G'.u, G'.v, G'.speed,
    G'.A, G'.B, G'.tube, G'.lo, G'.hi, G'.width,
    G'.parameters_sub, G'.parameters_open, G'.zero_mem, G'.position, G'.sections,
    hε, G'.buffer_pos, G'.radius_buffer, G'.buffer_width, G'.widths,
    (fun _ ↦ rfl), G'.support_sub, G'.corner_corner, G'.incoming_incoming,
    G'.outgoing_outgoing, G'.incoming_corner, G'.outgoing_corner, G'.incoming_outgoing,
    G'.corner_patch, G'.incoming_patch, G'.outgoing_patch, G'.charts, ?_, G'.tubes⟩
  intro k p hp x hx
  have hz : (p, x) ∈ V ×ˢ Ioo (0 : ℝ) ε := ⟨hp, hx⟩
  simpa only [R, dite_eq_left hz, G', NominalSupportGeometry.restrictParameters] using hpaths
    k ⟨(p, x), hz⟩

end Hilbert16.HostCyclicPassage
