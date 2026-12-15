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
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Paper.ForwardDulac
public import LeanPool.Hilbert16.Paper.RegularSectionTransport
public import LeanPool.Hilbert16.Proof.Geometry.SeparatedCyclicNeighborhoods
public import LeanPool.Hilbert16.Proof.Geometry.TransitionSectionAvoidance
public import LeanPool.Hilbert16.Proof.Geometry.CenteredSectionGeometry
public import LeanPool.Hilbert16.Proof.Geometry.SeparatedPassageDynamicsOfSmoothCenters
public import LeanPool.Hilbert16.Proof.Geometry.CoherentTerminalBallTransitions

/-!
# First returns through the source host's cyclic tube

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG node: `G11_FirstReturnTube`.

The source calls the composition a first return. This theorem states the missing
geometric assertion for the actual polynomial family and the existing passage predicates.
Neither first-return avoidance nor smoothness of a selected trajectory is an input.

The supplied sections may be too long to avoid distant pieces of the contour. The theorem
therefore restricts them, preserving their parametrizations, coordinates and branch hits.
The positive-side hypothesis spells out the source's inward coordinate convention, which
is not a field of `HostSectionGaps.Data`. The first and final section are both `last s`.
The conclusion supplies actual transitions on a common nonempty positive strip. A full
circuit is asserted only when its finitely many intermediate inputs are admissible.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16.HostCyclicPassage

open HostSourceFamily
open Hilbert16Target (Plane)

/-- Small inward sections of the source host admit a genuine first-return tube.

Source: §2.4, proof of `thm:host`, lines 269–280, with the corrected forward corner
direction of lines 253–267; `coord/PROOF_ROUTE.md`, Section 2, items 4–5.
The proof expands the source's omitted first-hit argument on its original contour.

`D₀` supplies the compatible fixed sections and actual labeled branch hits. `hhits`
is the smoothness of those hit coordinates supplied by SectionGapRegularity. It is
needed when restricting an arbitrary supplied section: raw `HostSectionGaps.Data`
does not assert continuity of its selected first hits. `hinward`
requires only a sufficiently short positive half of each nominal section to lie inside
the original Chebyshev region. This fixes the sign needed for the forward interior
saddle passage; it is available when choosing the coordinates in SectionGapRegularity.
The output `D` is a restriction: the parameter set and radii shrink, but section positions,
parametrizations, inverse coordinates and both signed branch coordinates are preserved.
Consequently the old moving-centered coordinates and gaps are unchanged on the new domain.
The old section outside its new radius is not the section to which first return is claimed.

`R` consists of actual local passages on precisely `D.parameters × (0,ε)`, so empty
transition domains cannot satisfy the conclusion. At the nominal parameter there is also
a nonempty interval of full admissible circuits. For perturbed parameters the conclusion
does not assume that every small input completes a circuit, nor that the final output
lies in `(0,ε)`. Every arbitrary chain in the selected neighborhoods with all its inputs
in `(0,ε)` agrees with these local maps and flight times. Its glued path is a first
return to the entire restricted physical section, including all its negative coordinates.

The local return `L` has a genuine open initial-coordinate neighborhood. Its map and time
are smooth, and its physical-time path has a smooth extension to an open set containing
every closed flight strip. The differential equation holds on that open set, including
both endpoints and every seam. All initial points use the same frozen parameter `p`.
No uniform time bound near the separatrices or complete global flow is asserted.

Proof (the nine steps of `G11_FirstReturnTube`, with section restriction made explicit):

1. G01 and G03 identify the source's finite embedded oriented contour, distinct hyperbolic
   corners and nonvanishing regular edges for the exact field at the fixed positive `T`.
   The supplied smooth hit coordinates vanish at parameter zero. G09E transports the
   source's local branch charts to these fixed sections. Uniqueness of the labeled
   separatrix and the section crossing identifies their hits with the supplied hits
   near zero; their continuity keeps them in this crossing neighborhood. Keep the same
   coordinate functions, so the stable-hit translation agrees at both ends of each step.

2. Use G11B_SeparatedCyclicNeighborhoods and G11A_EmbeddedRegularTube to choose small
   corner neighborhoods and regular tubes along the trimmed edges. Restrict each section
   to a small interval about its reference point, retaining a slightly larger closed
   interval for separation margins. Shrink the parameter neighborhood so both branch
   hits stay inside the smaller intervals. Restrict the old section functions and retain
   their coordinate values; their existing no-other-hit witnesses remain valid for the
   smaller section. Choose new cuts and regular corridors as necessary. This constructs
   `D` with all the displayed restriction identities and the same original field.

3. The inward hypothesis selects the traversable interior quadrant. Use G09's corrected
   forward passage from the stable-side entrance to the unstable-side exit in each
   parameter saddle chart. Each strictly positive input has a finite positive travel
   time and remains in the selected open sector. The incoming and outgoing regular
   pieces come from G09E in the same fixed section coordinates. Shrink all bounds by a
   finite minimum. The outgoing hit tends to its unstable branch as the input tends
   to zero, uniformly on a smaller parameter neighborhood, so each individual transition
   ends inside the next restricted section. This gives `N` and `R` on the full strip.

4. Each local flight time and exit coordinate is smooth at every positive input:
   apply G09D to that finite trajectory and the transverse hitting-time argument of G09E.
   There is no need for a common finite time bound as the input tends to zero. The common
   strip is open. At parameter zero, every local map is positive and tends to zero by
   the corrected Dulac formula and the zero gap. Finite composition then gives `δ>0`
   for which every initial input in `(0,δ)` completes all the required transitions.

5. The section parametrizations are smooth embeddings because their given smooth inverse
   coordinates are left inverses. Translation by the fixed stable coordinate preserves
   this fact and transversality. These give the displayed centered-section conclusions.

6. Fix `p` and an arbitrary chain in the selected neighborhoods. In a corner the two
   saddle coordinates are strictly monotone, and in each regular tube the flow coordinate
   is strictly increasing. Thus a contained transition cannot replace a selected passage
   by a later hit. ODE uniqueness identifies its exit coordinate, flight time and path
   with the corresponding member of `R`. The finite cyclic indexing matches section
   `previous k` to section `k`, starting and ending at `last s`.

7. Every middle neighborhood and every intermediate seam avoids the entire small initial
   section by the larger closed-section separation margin. The departure and arrival
   regular pieces are the positive and negative halves of the same embedded tube based
   on that section. Its time coordinate is zero exactly on the section, so the two
   half-tubes have no extra section hit. This proves avoidance at open-piece times and
   at seam times; neither assertion is assumed in `IsTransitionChain`.

8. Apply G11C_PassageChainFirstHit to these actual passages of the single field. Add
   their positive durations and translate each path by the sum of earlier durations.
   The adjacent endpoint values agree. Local ODE uniqueness glues the paths smoothly
   even at the seams. The total time is strictly positive since `S=4s²+2>0`. Step 7
   excludes every strictly intermediate section hit. The final point is in the initial
   section by the last transition, so the resulting path satisfies `IsFirstReturn`.

9. Smoothness of the finitely many local maps and open input margins give an open
   neighborhood of the initial coordinate with the same admissible itinerary. Its return
   map is `oneTurn R p`, and its time is the sum of the prefix-evaluated flights. G09D
   along the glued finite reference path, extended slightly at both ends, gives a common
   smooth ODE solution for nearby initial points. Uniqueness identifies it with the
   concatenations. Shrink the initial neighborhood so all its variable return times stay
   in this open flow domain. This supplies `L` and `Ω`, the seam agreement and all the
   claimed smoothness. Periodic extension, isolation and Floquet identities are not used.
-/
theorem firstReturnTube {s : ℕ} (d : HostSourceFamily.Data s) (T : ℝ) (hT : 0 < T)
    (D₀ : HostSectionGaps.Data d T)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
      (ε δ : ℝ) (R : TransitionMaps D N),
      D.parameters ⊆ D₀.parameters ∧
      D.sectionPosition = D₀.sectionPosition ∧
      (∀ k, (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
        (D.localData k).crossSection.parametrization =
          (D₀.localData k).crossSection.parametrization ∧
        (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
        ∀ p ∈ D.parameters,
          (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
          (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p) ∧
      0 < ε ∧ 0 < δ ∧ δ ≤ ε ∧
      (∀ k, R.domain k = D.parameters ×ˢ Ioo 0 ε) ∧
      (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.passage k z.1 z.2)
        (R.domain k)) ∧
      (∀ k, ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ R.flight k z.1 z.2)
        (R.domain k)) ∧
      (∀ x ∈ Ioo 0 δ, IsAdmissible R 0 x) ∧
      (∀ p ∈ D.parameters, ∀ k,
        ContDiffOn ℝ ∞ (HostSectionGaps.centeredParametrization D p k)
          (HostSectionGaps.centeredInterval D p k) ∧
        Topology.IsEmbedding (fun x : HostSectionGaps.centeredInterval D p k ↦
          HostSectionGaps.centeredParametrization D p k x) ∧
        ∀ x ∈ HostSectionGaps.centeredInterval D p k,
          deriv (HostSectionGaps.centeredParametrization D p k) x 0 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 1 -
            deriv (HostSectionGaps.centeredParametrization D p k) x 1 *
              parameterField d T p (HostSectionGaps.centeredParametrization D p k x) 0 ≠ 0) ∧
      (∀ p ∈ D.parameters, ∀ (coordinate : ℕ → ℝ) (flight : Edge s → ℝ)
        (path : Edge s → ℝ → Plane),
        IsTransitionChain D N p coordinate flight path →
        (∀ k : Edge s, coordinate k.val ∈ Ioo 0 ε) →
        (∀ k : Edge s,
          coordinate (k.val + 1) = R.passage k p (coordinate k.val) ∧
          flight k = R.flight k p (coordinate k.val)) ∧
        ∃ (L : LocalReturn D p (last s) (coordinate 0)) (Ω : Set (ℝ × ℝ)),
          L.map (coordinate 0) = coordinate (ChebyshevGeometry.size s) ∧
          L.flight (coordinate 0) = chainDuration flight ∧
          (∀ k : Edge s, ∀ t ∈ Icc 0 (flight k),
            L.path (coordinate 0) ((∑ j : Edge s, if j.val < k.val then flight j else 0) + t) =
              path k t) ∧
          (∀ x ∈ L.domain, IsAdmissible R p x ∧ L.map x = oneTurn R p x ∧
            L.flight x = chainDuration (fun k ↦ R.flight k p (prefixValue R p x k.val))) ∧
          ContDiffOn ℝ ∞ L.map L.domain ∧ ContDiffOn ℝ ∞ L.flight L.domain ∧
          IsOpen Ω ∧
          (∀ x ∈ L.domain, ∀ t ∈ Icc 0 (L.flight x), (t, x) ∈ Ω) ∧
          ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ L.path z.2 z.1) Ω ∧
          (∀ z ∈ Ω, HasDerivAt (L.path z.2)
            (parameterField d T p (L.path z.2 z.1)) z.1)) := by
  obtain ⟨D, N, ε, buffer, R, H, u, v, speed, A, B, tube, lo, hi, width, h⟩ :=
    coherentTerminalBallTransitions d T hT D₀ hhits hinward
  dsimp only at h
  rcases h with ⟨hgap, hball, hunique, hsub, hopen, hzero, hposition, hrestrict,
    hε, hbuffer, hradius,
    hbufferwidth, hwidth, hdomain, hcorners, hincoming, houtgoing, hincorner, houtcorner,
    hinout, hcornerpatch, hinpatch, houtpatch, hcharts, hpaths, htubes, hclock,
    hdepart, harrive⟩
  have hpatch : (D.localData (last s)).crossSection.image ⊆
      (D.localData (last s)).crossSection.parametrization '' Icc (-buffer) buffer := by
    rintro z ⟨a, ha, rfl⟩
    refine ⟨a, ⟨?_, ?_⟩, rfl⟩ <;> linarith [ha.1, ha.2]
  have havoid : ∀ (p : Parameters s) (k : Edge s) (x y duration : ℝ) (path : ℝ → Plane),
      IsTransition D N p k x y duration path →
      ∀ t ∈ Ioo 0 duration, path t ∉ (D.localData (last s)).crossSection.image := by
    intro p k x y duration path htransition
    exact transition_avoids_initial_section D N
      (fun k ↦ (hcornerpatch k).mono subset_closure hpatch)
      (fun k hk ↦ (hinpatch k hk).mono subset_closure hpatch)
      (fun k hk ↦ (houtpatch k hk).mono subset_closure hpatch)
      hdepart harrive htransition
  have hsections := fun p hp k ↦ centeredSection_geometry D p hp k
  have hcenters : ∀ k,
      ContDiffOn ℝ ∞ (fun p ↦ HostSectionGaps.movingCenter D p k) D.parameters := by
    intro k
    exact ((hhits k).1.mono hsub).congr
      (fun p hp ↦ ((hrestrict k).2.2.2 p hp).1)
  -- The coherent witness supplies full output and duration uniqueness for this same D,N,R.
  -- Keep its complete geometry and the original mono/congr bridge for moving centers.
  obtain ⟨δ, hδ, hδε, hpassage, hflight, hadmissible, hchain⟩ :=
    separatedPassageDynamicsOfSmoothCenters D₀ D N ε buffer R H u v speed A B tube lo hi width
      ⟨hε, hbuffer, hradius, hbufferwidth, hwidth, hdomain, hcorners, hincoming,
        houtgoing, hincorner, houtcorner, hinout, hcornerpatch, hinpatch, houtpatch,
        hcharts, hpaths, htubes, hclock⟩ hsections havoid hcenters hunique
  exact ⟨D, N, ε, δ, R, hsub, hposition, hrestrict, hε, hδ, hδε, hdomain,
    hpassage, hflight, hadmissible, hsections, hchain⟩

end Hilbert16.HostCyclicPassage
