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
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import LeanPool.Hilbert16.Proof.Geometry.CyclicNeighborhoodNominalSupports
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionParameterRestriction
public import LeanPool.Hilbert16.Topology.FiniteCompactTube

/-!
# Compact support data for cyclic neighborhoods

Source: §2.4, lines 253–280 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
`coord/PROOF_ROUTE.md`, Section 2 items 4–5.
DAG: `G11B_CyclicNeighborhoodAnalyticSupports`.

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

private def restrictCompactSupports {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} (K : CompactSupports D) (U : Set (Parameters s))
    (hU : IsOpen U) (h0 : (0 : Parameters s) ∈ U) (hUD : U ⊆ D.parameters) :
    CompactSupports (D.restrictParameters U hU h0 hUD) where
  incoming := K.incoming
  corner := K.corner
  outgoing := K.outgoing
  incoming_compact := K.incoming_compact
  corner_compact := K.corner_compact
  outgoing_compact := K.outgoing_compact
  vertex_mem := K.vertex_mem
  incoming_reference := K.incoming_reference
  outgoing_reference := K.outgoing_reference
  corner_incoming_reference := K.corner_incoming_reference
  corner_outgoing_reference := K.corner_outgoing_reference

private def shrinkNeighborhoods {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D : HostSectionGaps.Data d T} (N : Neighborhoods D) (K : CompactSupports D)
    (U : Set (Parameters s)) (hU : IsOpen U) (h0 : (0 : Parameters s) ∈ U)
    (hUD : U ⊆ D.parameters) (W : Edge s → Set Plane) (hW : ∀ k, IsOpen (W k))
    (hin : ∀ k, K.incoming k ⊆ W (previous k)) (hout : ∀ k, K.outgoing k ⊆ W k) :
    Neighborhoods (D.restrictParameters U hU h0 hUD) where
  incoming := fun k ↦ N.incoming k ∩ W (previous k)
  corner := N.corner
  outgoing := fun k ↦ N.outgoing k ∩ W k
  incoming_open := fun k ↦ (N.incoming_open k).inter (hW _)
  corner_open := N.corner_open
  outgoing_open := fun k ↦ (N.outgoing_open k).inter (hW _)
  vertex_mem := N.vertex_mem
  incoming_reference := fun k t ht ↦ ⟨N.incoming_reference k t ht,
    hin k (K.incoming_reference k t ht)⟩
  outgoing_reference := fun k t ht ↦ ⟨N.outgoing_reference k t ht,
    hout k (K.outgoing_reference k t ht)⟩
  corner_incoming_reference := N.corner_incoming_reference
  corner_outgoing_reference := N.corner_outgoing_reference
  sector := N.sector
  sector_open := fun p hp ↦ N.sector_open p (hUD hp)
  sector_sub := fun p hp ↦ N.sector_sub p (hUD hp)
  sector_avoids_vertex := fun p hp ↦ N.sector_avoids_vertex p (hUD hp)

/-- Construct the compatible cyclic neighborhoods, saddle charts, local transition
strip and common regular tubes for the specified source family. The conclusion stops
at the physical-time ODE identity for tube slices. The inverse-coordinate evolution
and whole-section avoidance are proved separately from these data.

Source: §2.4, lines 253–280; DAG `G11B_CyclicNeighborhoodAnalyticSupports`.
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
   C08_CompactProductNeighborhood gives a common parameter neighborhood and a FIXED
   open spatial neighborhood of this core inside every retained tube image. This
   uniform set containment, not just continuity of a selected trajectory, is what
   permits arbitrary contained integral curves in the final avoidance conclusions.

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
theorem cyclicNeighborhoodAnalyticSupports {s : ℕ} (d : HostSourceFamily.Data s)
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
        D.parameters ×ˢ (N.outgoing e ∪ N.incoming (ChebyshevGeometry.next e)) ⊆
          (tube e).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)) := by
  obtain ⟨D, N, ε, buffer, R, K, H, u, v, speed, A, B, tube, lo, hi, width,
    hsub, hDopen, hDzero, hposition, hsections, hε, hbuffer, hrbuffer, hbwidth,
    hrwidth, hdomain, hKN, hcc, hii, hoo, hic, hoc, hio, hcP, hiP, hoP,
    hcharts, hpaths, htubes⟩ :=
    cyclicNeighborhoodNominalSupports d T hT D₀ reference hhits hinward
  obtain ⟨U, W, hU, h0, hUD, hW⟩ := Hilbert16.finiteCompactTube
    (0 : Parameters s) D.parameters hDopen hDzero
    (fun e ↦ K.outgoing e ∪ K.incoming (ChebyshevGeometry.next e))
    (fun e ↦ (K.outgoing_compact e).union (K.incoming_compact _))
    (fun e ↦ (tube e).target) (fun e ↦ (tube e).open_target)
    (fun e ↦ (htubes e).2.2.2.2.2.2.2.2.1)
  let D' := D.restrictParameters U hU h0 hUD
  have hin (k : Edge s) : K.incoming k ⊆ W (previous k) := by
    intro z hz
    apply (hW (previous k)).2.1
    exact Or.inr (by simpa only [next_previous] using hz)
  have hout (k : Edge s) : K.outgoing k ⊆ W k :=
    fun z hz ↦ (hW k).2.1 (Or.inl hz)
  let K' : CompactSupports D' := restrictCompactSupports K U hU h0 hUD
  let N' : Neighborhoods D' :=
    shrinkNeighborhoods N K U hU h0 hUD W (fun k ↦ (hW k).1) hin hout
  have hKN' (k : Edge s) : K'.incoming k ⊆ N'.incoming k ∧
      K'.corner k ⊆ N'.corner k ∧ K'.outgoing k ⊆ N'.outgoing k :=
    ⟨fun z hz ↦ ⟨(hKN k).1 hz, hin k hz⟩, (hKN k).2.1,
      fun z hz ↦ ⟨(hKN k).2.2 hz, hout k hz⟩⟩
  let R' : TransitionMaps D' N' := {
    domain := fun _ ↦ U ×ˢ Ioo (0 : ℝ) ε
    domain_open := fun _ ↦ hU.prod isOpen_Ioo
    passage := R.passage
    flight := R.flight
    path := R.path
    realizes := by
      rintro k ⟨p, x⟩ ⟨hp, hx⟩
      have hR := R.realizes k (p, x) (by rw [hdomain]; exact ⟨hUD hp, hx⟩)
      obtain ⟨entry, exit, a, b, he, hee, hef, ha, hb, hentry, hexit,
        hpin, hpcorner, hpout⟩ := hpaths k p (hUD hp) x hx
      obtain ⟨_, hpositive, hxcenter, hycenter, hflight, hode, hstart, hend, _⟩ := hR
      refine ⟨hp, hpositive, hxcenter, hycenter, hflight, hode, hstart, hend,
        entry, exit, he, hee, hef, ?_, ?_, ?_⟩
      · exact fun t ht ↦ (hKN' k).1 (hpin t ht)
      · intro t ht
        change R.path k p x t ∈ N.sector p k
        rw [(hcharts k).2.2.2.1 p (hUD hp) |>.2.2.2]
        obtain ⟨z, hz, heq⟩ := hpcorner t ht
        refine ⟨z, ⟨⟨hz.1.1, ?_⟩, ⟨hz.2.1, ?_⟩⟩, heq⟩
        · linarith [(hcharts k).1, hz.1.2]
        · linarith [(hcharts k).2.1, hz.2.2]
      · exact fun t ht ↦ (hKN' k).2.2 (hpout t ht) }
  let tube' := fun e ↦ (tube e).restrOpen (Prod.fst ⁻¹' U) (hU.preimage continuous_fst)
  refine ⟨D', N', ε, buffer, R', K', H, u, v, speed, A, B, tube', lo, hi, width,
    hUD.trans hsub, hU, h0, hposition, ?_, hε, hbuffer, hrbuffer, hbwidth,
    hrwidth, (fun _ ↦ rfl), hKN', hcc, hii, hoo, hic, hoc, hio, hcP, hiP, hoP,
    ?_, ?_, ?_⟩
  · intro k
    exact ⟨(hsections k).1, (hsections k).2.1, (hsections k).2.2.1,
      fun p hp ↦ (hsections k).2.2.2 p (hUD hp)⟩
  · intro k
    obtain ⟨hu, hv, hs, hbox, hH, hHi, hA, hB, hfield, hinface, houtface, hquad⟩ :=
      hcharts k
    exact ⟨hu, hv, hs, fun p hp ↦ hbox p (hUD hp),
      hH.mono (Set.prod_mono hUD Subset.rfl),
      hHi.mono (fun z hz ↦ ⟨hUD hz.1, hz.2⟩),
      hA.mono (Set.prod_mono hUD Subset.rfl),
      hB.mono (Set.prod_mono hUD Subset.rfl),
      fun p hp ↦ hfield p (hUD hp), hinface, houtface, hquad⟩
  · exact fun k p hp x hx ↦ hpaths k p (hUD hp) x hx
  · intro e
    obtain ⟨hl, hh, hw, hsource, ht, hti, hforward, hback, hbase, hstart, hode⟩ := htubes e
    have hsource' : (tube' e).source =
        U ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) := by
      change (tube e).source ∩ (Prod.fst ⁻¹' U) = _
      rw [hsource]
      ext z
      constructor
      · exact fun hz ↦ ⟨hz.2, hz.1.2⟩
      · exact fun hz ↦ ⟨⟨hUD hz.1, hz.2⟩, hz.1⟩
    refine ⟨hl, hh, hw, hsource', ht.mono inter_subset_left,
      hti.mono inter_subset_left, fun z hz ↦ hforward z hz.1,
      fun z hz ↦ hback z hz.1, ?_,
      fun p hp r hr ↦ hstart p (hUD hp) r hr,
      fun p hp t ht r hr ↦ hode p (hUD hp) t ht r hr⟩
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    have hzW : z ∈ W e := by
      rcases hz with hz | hz
      · exact hz.2
      · simpa only [previous_next] using hz.2
    have hzT := (hW e).2.2 ⟨hp, hzW⟩
    change (p, z) ∈ (tube e).target ∩ (tube e).symm ⁻¹' (Prod.fst ⁻¹' U)
    exact ⟨hzT, by change ((tube e).symm (p, z)).1 ∈ U; rw [hback _ hzT]; exact hp⟩

end Hilbert16.HostCyclicPassage
