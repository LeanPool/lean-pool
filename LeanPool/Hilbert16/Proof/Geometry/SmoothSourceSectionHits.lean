/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSaddleData
public import LeanPool.Hilbert16.Proof.Geometry.VaryingRateLocalData
public import LeanPool.Hilbert16.Proof.Geometry.SaddleHalfOrbitComparison
public import LeanPool.Hilbert16.Proof.Geometry.FirstHitEndpoint
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionLocalData
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionZeroSlice
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionHitChoice

/-!
# Jointly smooth section hits for the specified source family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 239–250,
and §2.4, lines 269–280; `coord/PROOF_ROUTE.md`, Section 2, items 3–5.
DAG node: `G11D_SmoothSourceSectionHits`.

For each fixed finite positive T, construct the existing `HostSectionGaps.Data` for
the exact source polynomial family. Smoothness is joint in the splitting parameters
q and the saddle-ratio parameter τ. The entire small q = 0 slice has zero gap, even
though its orbit speeds and endpoint eigenvalues vary. The final clause states
independence of local auxiliary choices as equality on a common open neighborhood.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set HostSourceFamily HostSectionGaps
open scoped ContDiff

/-- Construct actual source-compatible section hits, their joint smoothness and their
zero slice, retaining the supplied section coordinates and interior edge positions.
The standing assumptions `s ≥ 2`, the exact cyclic source geometry and positive nominal
ratios are fields of `HostSourceFamily.Data`. The supplied sections need only be
transverse at their centers for the reference field. Their radii may be shortened.

Source: §2.3, lines 239–250, and §2.4, lines 269–280, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; PROOF_ROUTE Section 2, items 3–5.
The proof expands the source's omitted analytic construction without adding a gap
regularity or local-hit existence hypothesis. In particular, the source algebra and
saddle assertions are proof inputs, not assumptions about a replacement vector field.

Proof (to be formalized in stage 3):

1. Apply G11D_SourceEdgeSaddleData to d and this finite positive T. On a strip
   `|τ| < δ ≤ ratioRadius d`, it gives joint smoothness on the whole parameter/state
   space, fixed saddle endpoints, and fixed unit eigenrays obtained by normalizing
   the outgoing edge tangent and the negative incoming tangent. The signed rates
   are smooth in τ, with positive outgoing and negative incoming rates and opposite
   eigenvalues at both endpoints. These assertions hold for every q in the strip.
   Each zero-q edge has a complete regular injective orbit with exactly that edge
   image, the specified endpoint/ray limits, and any chosen interior point at time
   zero. Take the given section position as that point and τ = 0 for the reference
   orbit. Thus all hypotheses of `SeparatrixGap.varyingRateLocalData` hold with
   parameter space `Parameters s` and field domain `univ`. Endpoint Jacobians need
   not be constant as τ varies.

2. Apply that constructor on every edge. It gives an open neighborhood W_e of zero,
   the shortened section with exactly the original parametrization, coordinate
   domain and coordinate, and genuine original-field unstable/stable half-orbit
   witnesses. It retains the source endpoints and selected rays on W_e, fixed
   positive radii, compact regular corridors, positive time windows, and smooth
   physical and signed hits. It also gives positive reference travel times Tminus
   and Tplus, reference tails in the local balls and reference transport arcs in
   the corridors. The whole reference orbit meets the shortened section only at
   time zero. No perturbed connection is presumed.

3. The reference orbit has a strictly increasing arc coordinate mapping the real
   line onto (0,1). Its values at -Tminus and Tplus give spatial cuts l_e and u_e,
   with `0 < l_e < position e < u_e < 1`. Its backward tail covers the edge interval
   (0,l_e], its forward tail covers [u_e,1), and its finite transports cover
   [l_e,position e] and [position e,u_e]. The reference ball/corridor assertions
   are therefore exactly the four subarc fields required by `HostSectionGaps.Data`.
   These are assertions about the reference edge, not about a perturbed orbit lying
   on that edge. The normalized tangent formulas give the outgoing/incoming
   direction fields with positive scalar coefficients in the existing Plane norm.

4. Intersect the finitely many W_e and the allowed τ strip. Restrict every route
   and local datum to this common open parameter neighborhood U, retaining its
   total coordinate functions, section, domain, balls, corridors and time windows.
   All parameter-dependent certificates restrict along U ⊆ W_e; all reference
   geometric certificates are unchanged. Package these data and spatial cuts into
   the existing `HostSectionGaps.Data d T`. Its sectionPosition is the supplied
   position function and every local field domain is exactly univ. Restriction
   preserves smoothness of scalar and physical hits. `ContDiffOn.sub` gives each
   scalar gap, and `contDiffOn_pi` gives smoothness of the existing vector `gap D`.

5. Fix any (0,τ) in U. G11D_SourceEdgeSaddleData gives a complete orbit for this
   field through each fixed section center, with the same edge image and endpoint
   unit rays as the τ = 0 reference. Since that reference meets the shortened
   section only at its center, injectivity of the new orbit shows it also has no
   other hit. Compare its backward half with the constructed unstable-hit witness
   using `SeparatrixGap.saddleHalfOrbitComparison`, with the constructed outgoing
   route and ε = 1. The curves share the original field, endpoint and normalized
   ray, and lie in its smooth domain univ. That comparison does not require the
   zero-q orbit to fit the constructed corridor or travel window. Apply
   `SeparatrixGap.signedEndpoint_eq_of_halfOrbitComparison` to the common section
   and its two first-hit endpoints: the unstable signed coordinate equals zero.
   Apply the same comparison with the incoming route and ε = -1 for the stable
   halves. Both scalar coordinates are zero, both physical endpoints are the
   fixed section origin, and subtraction gives the zero gap vector. Different
   values of τ need not give equal time parametrizations or equal vector fields.

6. For auxiliary-choice independence, let D' be any other source-compatible datum
   with the same section functions and continuous scalar hit coordinates. Its
   parameters are open and contain zero by any of its LocalData fields; the edge
   index has size 4s²+2 and is nonempty. For each edge choose a positive common
   section radius smaller than both radii. All four scalar coordinates vanish at
   zero and are continuous there. Finitely many continuity restrictions therefore
   give an open W containing zero inside both parameter sets, on which all four
   hits lie in their common shorter section intervals. Equality of parametrizations
   lets us identify these as one section patch. Each half-orbit avoids its own
   larger section, hence avoids this common patch at strict half-times.

   At any p in W, the two source outgoing equilibria coincide, and their rays are
   positive multiples of the same nonzero tangent. Unit length forces the multiples
   to agree; the incoming rays agree in the same way. Use D's route in
   `saddleHalfOrbitComparison` for the two genuine half-orbits. All their points
   lie in D's field domain univ, regardless of the domain chosen by D'. The first-hit
   endpoint lemma on the common patch gives equality of unstable coordinates,
   and ε = -1 gives equality of stable coordinates. The matching parametrizations
   give equality of physical hits; subtraction gives equality of gaps throughout
   W. This requires no equality of seeds, balls, corridors or time windows, and
   makes no assertion about unrelated later global returns.

The neighborhood may depend on T. Either section orientation and nonzero q are
allowed; only on the full small q = 0 slice are the two hits asserted to coincide.
No smooth choice of complete infinite-time trajectories is asserted or differentiated.
The uniqueness clause uses continuity only and is a local germ assertion: all values
outside the common neighborhood remain arbitrary extensions.
-/
theorem smoothSourceSectionHits {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T)
    (sections : Edge s → SeparatrixGap.SignedSection)
    (position : Edge s → ℝ) (hposition : ∀ e, position e ∈ Ioo (0 : ℝ) 1)
    (hcenter : ∀ e, (sections e).parametrization 0 = edgePoint d e (position e))
    (htransverse : ∀ e,
      (deriv (sections e).parametrization 0) 0 *
          parameterField d T 0 (edgePoint d e (position e)) 1 -
        (deriv (sections e).parametrization 0) 1 *
          parameterField d T 0 (edgePoint d e (position e)) 0 ≠ 0) :
    ∃ D : HostSectionGaps.Data d T,
      IsOpen D.parameters ∧ (0 : Parameters s) ∈ D.parameters ∧
      (∀ p ∈ D.parameters, |p.2| < ratioRadius d) ∧
      D.sectionPosition = position ∧
      (∀ e, (D.localData e).domain = univ) ∧
      (∀ e, (D.localData e).crossSection.radius ≤ (sections e).radius ∧
        (D.localData e).crossSection.parametrization = (sections e).parametrization ∧
        (D.localData e).crossSection.coordinateDomain = (sections e).coordinateDomain ∧
        (D.localData e).crossSection.coordinate = (sections e).coordinate) ∧
      (∀ e, ContDiffOn ℝ ∞ (D.localData e).unstableCoordinate D.parameters ∧
        ContDiffOn ℝ ∞ (D.localData e).stableCoordinate D.parameters ∧
        ContDiffOn ℝ ∞ (D.localData e).unstableIntersection D.parameters ∧
        ContDiffOn ℝ ∞ (D.localData e).stableIntersection D.parameters) ∧
      ContDiffOn ℝ ∞ (gap D) D.parameters ∧
      (∀ τ : ℝ, (0, τ) ∈ D.parameters →
        (∀ e, (D.localData e).unstableCoordinate (0, τ) = 0 ∧
          (D.localData e).stableCoordinate (0, τ) = 0 ∧
          (D.localData e).unstableIntersection (0, τ) = (sections e).parametrization 0 ∧
          (D.localData e).stableIntersection (0, τ) = (sections e).parametrization 0) ∧
        gap D (0, τ) = 0) ∧
      (∀ D' : HostSectionGaps.Data d T,
        (∀ e,
          (D'.localData e).crossSection.parametrization = (sections e).parametrization ∧
          (D'.localData e).crossSection.coordinate = (sections e).coordinate) →
        (∀ e, ContinuousOn (D'.localData e).unstableCoordinate D'.parameters ∧
          ContinuousOn (D'.localData e).stableCoordinate D'.parameters) →
        ∃ W : Set (Parameters s),
          IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ D.parameters ∩ D'.parameters ∧
          (∀ e,
            EqOn (D.localData e).unstableCoordinate (D'.localData e).unstableCoordinate W ∧
            EqOn (D.localData e).stableCoordinate (D'.localData e).stableCoordinate W ∧
            EqOn (D.localData e).unstableIntersection (D'.localData e).unstableIntersection W ∧
            EqOn (D.localData e).stableIntersection (D'.localData e).stableIntersection W) ∧
          EqOn (gap D) (gap D') W) := by
  obtain ⟨δ, hδ, hδratio, ⟨A⟩⟩ := SourceEdgeSaddleData.sourceEdgeSaddleData d T hT
  obtain ⟨D, hopen, hzero, hstrip, hpos, hglobal, hsections, hsmooth, hunique⟩ :=
    sourceSectionLocalData A hδ sections position hposition hcenter htransverse
  refine ⟨D, hopen, hzero, fun p hp ↦ (hstrip p hp).trans_le hδratio,
    hpos, hglobal, hsections, hsmooth, ?_, ?_, ?_⟩
  · exact contDiffOn_pi.mpr fun e ↦ (hsmooth e).1.sub (hsmooth e).2.1
  · intro τ hp
    obtain ⟨hhits, hgap⟩ := sourceSectionZeroSlice A D hglobal hunique τ (hstrip (0, τ) hp) hp
    refine ⟨fun e ↦ ?_, hgap⟩
    obtain ⟨hu, hs, huint, hsint⟩ := hhits e
    exact ⟨hu, hs, huint.trans (congrFun (hsections e).2.1 0),
      hsint.trans (congrFun (hsections e).2.1 0)⟩
  · intro D' hsections' hcont'
    exact sourceSectionHitChoice D D' hglobal
      (fun e ↦ (hsections e).2.1.trans (hsections' e).1.symm)
      (fun e ↦ ⟨(hsmooth e).1.continuousOn, (hsmooth e).2.1.continuousOn⟩) hcont'

end Hilbert16
