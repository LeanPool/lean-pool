/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.SignedSectionRestriction
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Proof.Analysis.EmbeddedRegularTube
public import LeanPool.Hilbert16.Proof.Geometry.VaryingRateSeedPassages
public import LeanPool.Hilbert16.Proof.Geometry.ReferenceConnectionLocalSection
public import LeanPool.Hilbert16.Proof.Geometry.IsolatedReferenceSection
public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassageHits

/-!
# Smooth local connection data with varying saddle rates

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 205–213,
§2.3, lines 232–250, and §2.4, lines 265–280; `coord/PROOF_ROUTE.md`, Section 2,
items 3–5. DAG node: `G11D_VaryingRateLocalData`.

This is the local analytic construction omitted by the source, with its hypotheses
made explicit. It uses the existing geometric `LocalData` and its actual half-orbit
witnesses. The selected eigenrays are fixed, but the rates and spatial Jacobians may
vary with the parameter. Only the reference parameter is assumed to have a connection.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap

open Hilbert16Target (Plane)

/-- Construct smooth, geometrically certified section hits for a connection between
fixed saddles with fixed selected eigenrays and continuously varying signed rates.
The open neighborhood and its base point are certified by `D.parameters_open` and
`D.zero_mem`; the positive shortened radius by `D.crossSection.radius_pos`.
`D.unstable_hit` and `D.stable_hit` give genuine original-field half-orbits for every
parameter in that neighborhood, including confinement and absence of other crossings.

Source: §2.2, lines 205–213; §2.3, lines 232–250; §2.4, lines 265–280; PROOF_ROUTE,
Section 2, items 3–5. The following proof expands the source's local analytic step;
it does not invoke the fixed-linearization theorem `connectionLocalExistence`.

Proof: First use `SignedSection.uniformlyTransverse` to restrict the parameter set and
section radius. Replace its output section, if necessary, by `S.shorten` at the same
radius. The equal parametrizations transfer domain membership and transversality,
while `shorten` retains the original coordinate domain and both total coordinate maps.
All later section restrictions use this same construction.

At each endpoint, eigenvectors for the two opposite-sign eigenvalues are independent
and give real diagonalizing coordinates in dimension two. Choose continuous linear
equivalences identifying Q with `Fin m → ℝ` and Plane with `ℝ × ℝ`. Apply
`parameter_saddle_charts` at both fixed equilibria and transfer back. This theorem
allows the linearization to vary with the parameter. Its positive and negative rates
equal the supplied selected rates, since a two-dimensional saddle has exactly one
eigenvalue of each sign. Orient the selected chart axes at zero using the prescribed
unit rays. After shrinking to a connected parameter ball, the normalized derivatives
of these axes agree with those rays: each is a continuous choice of one of the two
unit vectors in the same simple eigenline, so its sign cannot change.

Choose small balls about a and b, uniformly inside the allowed field slices, disjoint
from a short closed central section. Compactness of a smaller closed parameter ball
and uniform continuity of the charts put sufficiently short chart-axis segments in
these balls. The scalar exponential contraction estimates keep their nonzero seeds
inside for all negative unstable times or positive stable times. Uniqueness prevents
any nonzero seed from reaching the equilibrium in finite time. At zero the reference
tails eventually lie in the chart images; chart confinement identifies them with the
selected half-axes. Pick transverse seed sections through sufficiently far-tail points
`γ (-Tminus)` and `γ Tplus`, with both Tminus and Tplus positive.
G09A5_TransverseSeparatrixSections gives smooth seed points for nearby parameters.

The reference orbit is injective: a repeated point and autonomous ODE uniqueness would
force periodicity, incompatible with its distinct endpoint limits. Apply
`embeddedRegularTube` to a regular finite reference segment containing both seeds and
the central point, extended slightly past the seeds. In this tube, flow time increases
at unit speed and the central section has time coordinate zero. To exclude all other
reference crossings, the far tails are already in balls avoiding the central section;
the remaining bounded-time pieces outside a small central time interval form a compact
set missing `γ 0`. Shorten the closed central section to avoid that compact set.
Local transversality handles the small central interval. Thus the whole reference
orbit meets the shortened section only at time zero.

Choose fixed positive open time windows around Tminus and Tplus, and compact regular
corridors containing the two reference transport arcs in their interiors, inside the
field domain and tube. Such corridors follow by compact thickening in the finite
dimensional plane. Joint continuity and compactness make them regular and inside every
nearby field slice. Apply `localPassage` and `smoothODEDependence` to the smoothly moving
seeds and the central section, reversing V for incoming transport. Shrink the common
parameter neighborhood so all transport paths stay in the corridors and all travel
times stay in their fixed windows. Tube coordinates and compact separation exclude
additional central hits on these transported pieces.

Join each transported segment to its confined asymptotic axis half-orbit. ODE local
uniqueness identifies the pieces near their common seed and proves differentiability
at the join. Shift each central hit to time zero and reverse incoming time back, so
both joined curves solve V, on `Iic 0` and `Ici 0` respectively. Exponential estimates
give the endpoint limits. The nonzero axis sign and the first-order chart expansion
give precisely the prescribed normalized rays. Confined tails avoid the section;
the tube controls the remaining pieces. Together with the fixed corridors and windows,
these supply every `IsUnstableHit` and `IsStableHit` clause.

Keep the two smooth physical endpoints u and v and set their signed coordinates to
`S.coordinate ∘ u` and `S.coordinate ∘ v`. The section left-inverse identity converts
the existential crossing coordinates into exactly these coordinates. Smooth composition
gives their joint smoothness, and identifies the `LocalData` intersections with u and v.
At zero, the reference trajectories give u(0) = v(0) = γ(0), so both coordinates vanish.
Package all these witnesses into D, taking its domain to be exactly Ω and its routes'
equilibria, rays and rates to be the supplied ones on W. Total extensions outside W
are immaterial. Keep Tminus, Tplus and the reference ball/corridor certificates, as
needed for the spatial cut locations of the source-family host. No connection for
nonzero parameters is assumed or asserted.

Zero-dimensional parameter spaces and either section orientation are allowed. The
distinct-endpoint assumption rules out the periodic-reference obstruction; no
nonresonance or fixed spatial linearization assumption is needed.
-/
theorem varyingRateLocalData
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (Ω : Set (Q × Plane)) (hΩ : IsOpen Ω)
    (V : Q → Plane → Plane)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (a b : Plane) (hab : a ≠ b)
    (hends : ∀ q ∈ U, (q, a) ∈ Ω ∧ (q, b) ∈ Ω)
    (hequilibria : ∀ q ∈ U, V q a = 0 ∧ V q b = 0)
    (ra rb : Plane) (hunit : ‖ra‖ = 1 ∧ ‖rb‖ = 1)
    (lambda kappa : Q → ℝ)
    (hlambda : ContinuousOn lambda U) (hkappa : ContinuousOn kappa U)
    (hrates : ∀ q ∈ U, 0 < lambda q ∧ kappa q < 0)
    (heigenvectors : ∀ q ∈ U,
      fderiv ℝ (V q) a ra = lambda q • ra ∧
      fderiv ℝ (V q) b rb = kappa q • rb)
    (hopposite : ∀ q ∈ U,
      (∃ (r : ℝ) (w : Plane), lambda q * r < 0 ∧ w ≠ 0 ∧
        fderiv ℝ (V q) a w = r • w) ∧
      (∃ (r : ℝ) (w : Plane), kappa q * r < 0 ∧ w ≠ 0 ∧
        fderiv ℝ (V q) b w = r • w))
    (γ : ℝ → Plane) (hγ : IsIntegralCurve γ (fun _ ↦ V 0))
    (hγdomain : ∀ t : ℝ, (0, γ t) ∈ Ω)
    (hγregular : ∀ t : ℝ, V 0 (γ t) ≠ 0)
    (hbackward : Tendsto γ atBot (𝓝 a)) (hforward : Tendsto γ atTop (𝓝 b))
    (hbackwardRay : Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atBot (𝓝 ra))
    (hforwardRay : Tendsto (fun t ↦ ‖γ t - b‖⁻¹ • (γ t - b)) atTop (𝓝 rb))
    (S : SignedSection) (hcenter : S.parametrization 0 = γ 0)
    (htransverse : (deriv S.parametrization 0) 0 * V 0 (γ 0) 1 -
      (deriv S.parametrization 0) 1 * V 0 (γ 0) 0 ≠ 0) :
    ∃ (W : Set Q) (D : LocalData W V),
      W ⊆ U ∧ D.domain = Ω ∧
      D.crossSection.radius ≤ S.radius ∧
      D.crossSection.parametrization = S.parametrization ∧
      D.crossSection.coordinateDomain = S.coordinateDomain ∧
      D.crossSection.coordinate = S.coordinate ∧
      (∀ q ∈ W, D.outgoing.equilibrium q = a ∧ D.incoming.equilibrium q = b) ∧
      (∀ q ∈ W, D.outgoing.ray q = ra ∧ D.incoming.ray q = rb) ∧
      (∀ q ∈ W, D.outgoing.rate q = lambda q ∧ D.incoming.rate q = kappa q) ∧
      (∃ Tminus Tplus : ℝ,
        Tminus ∈ Ioo D.outgoing.timeMin D.outgoing.timeMax ∧
        Tplus ∈ Ioo D.incoming.timeMin D.incoming.timeMax ∧
        (∀ t ≤ -Tminus, γ t ∈ Metric.ball a D.outgoing.radius) ∧
        (∀ t, Tplus ≤ t → γ t ∈ Metric.ball b D.incoming.radius) ∧
        (∀ t ∈ Icc (-Tminus) 0, γ t ∈ D.outgoing.corridor) ∧
        (∀ t ∈ Icc 0 Tplus, γ t ∈ D.incoming.corridor)) ∧
      (∀ t : ℝ, γ t ∈ D.crossSection.image → t = 0) ∧
      ContDiffOn ℝ ∞ D.unstableCoordinate W ∧
      ContDiffOn ℝ ∞ D.stableCoordinate W ∧
      ContDiffOn ℝ ∞ D.unstableIntersection W ∧
      ContDiffOn ℝ ∞ D.stableIntersection W := by
  obtain ⟨U₀, S₁, hU₀, hz₀, hU₀U, hr₁, hp₁, hc₁, hdom₁, htr₁⟩ :=
    S.uniformlyTransverse U hU hzero Ω hΩ V hV
      (by simpa only [hcenter] using hγdomain 0)
      (by simpa only [hcenter] using htransverse)
  -- Use the original coordinate domain as well as the original total coordinate maps.
  let S₀ := S.shorten S₁.radius S₁.radius_pos hr₁
  have hdom₀ : ∀ q ∈ U₀, ∀ s ∈ Ioo (-S₀.radius) S₀.radius,
      (q, S₀.parametrization s) ∈ Ω := by
    intro q hq s hs
    simpa only [S₀, SignedSection.shorten, hp₁] using hdom₁ q hq s hs
  have htr₀ : ∀ q ∈ U₀, ∀ s ∈ Ioo (-S₀.radius) S₀.radius,
      (deriv S₀.parametrization s) 0 * V q (S₀.parametrization s) 1 -
        (deriv S₀.parametrization s) 1 * V q (S₀.parametrization s) 0 ≠ 0 := by
    intro q hq s hs
    simpa only [S₀, SignedSection.shorten, hp₁] using htr₁ q hq s hs
  let Ω₀ : Set Plane := {z | (0, z) ∈ Ω}
  have hΩ₀ : IsOpen Ω₀ := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hV₀ : ContDiffOn ℝ ∞ (V 0) Ω₀ :=
    hV.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz ↦ hz)
  obtain ⟨hunique, δ, ρ, hδ, hρ, hlocal⟩ :=
    referenceConnectionLocalSection Ω₀ hΩ₀ (V 0) hV₀ a b hab γ hγ
      hγdomain hbackward hforward S₀ hcenter htransverse
  have ha : a ≠ γ 0 := by
    intro he
    apply hγregular 0
    rw [← he]
    exact (hequilibria 0 hzero).1
  have hb : b ≠ γ 0 := by
    intro he
    apply hγregular 0
    rw [← he]
    exact (hequilibria 0 hzero).2
  have h0 : (0 : ℝ) ∈ Ioo (-S₀.radius) S₀.radius :=
    ⟨neg_neg_of_pos S₀.radius_pos, S₀.radius_pos⟩
  obtain ⟨r, hr, hrS₀, hnoCross⟩ :=
    isolatedReferenceSection γ S₀.parametrization hγ.continuous
      (S₀.parametrization_smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0))
      a b hbackward hforward ha hb hcenter hunique δ ρ S₀.radius hδ hρ
      S₀.radius_pos hlocal
  let S₂ := S₀.shorten r hr hrS₀
  have hsub₂ : Ioo (-S₂.radius) S₂.radius ⊆ Ioo (-S₀.radius) S₀.radius :=
    Ioo_subset_Ioo (neg_le_neg hrS₀) hrS₀
  obtain ⟨W, R, outgoing, incoming, u, v, hW, hzW, hWU₀, hrR, hpR, hdR, hcR,
      heq, hrays, hratesR, href, hu, hv, hu0, hv0, huPieces, hvPieces⟩ :=
    varyingRateSeedPassages U₀ hU₀ hz₀ Ω hΩ V hV a b hab
      (fun q hq ↦ hends q (hU₀U hq)) (fun q hq ↦ hequilibria q (hU₀U hq))
      ra rb hunit lambda kappa (hlambda.mono hU₀U) (hkappa.mono hU₀U)
      (fun q hq ↦ hrates q (hU₀U hq)) (fun q hq ↦ heigenvectors q (hU₀U hq))
      (fun q hq ↦ hopposite q (hU₀U hq)) γ hγ hγdomain hγregular
      hbackward hforward hbackwardRay hforwardRay S₂ hcenter
      (fun q hq s hs ↦ hdom₀ q hq s (hsub₂ hs))
      (fun q hq s hs ↦ htr₀ q hq s (hsub₂ hs)) hnoCross
  have hinterval : Ioo (-R.radius) R.radius ⊆ Ioo (-S₂.radius) S₂.radius :=
    Ioo_subset_Ioo (neg_le_neg hrR) hrR
  have huhit : ∀ q ∈ W, ∃ s, IsUnstableHit outgoing q s ∧ u q = R.parametrization s := by
    intro q hq
    obtain ⟨s, ⟨B⟩, hs⟩ := huPieces q hq
    exact ⟨s, (branchSeedPassageHits outgoing q hq s 1 B).1 rfl, hs⟩
  have hvhit : ∀ q ∈ W, ∃ s, IsStableHit incoming q s ∧ v q = R.parametrization s := by
    intro q hq
    obtain ⟨s, ⟨B⟩, hs⟩ := hvPieces q hq
    exact ⟨s, (branchSeedPassageHits incoming q hq s (-1) B).2 rfl, hs⟩
  have hucoord : ∀ q ∈ W, IsUnstableHit outgoing q (R.coordinate (u q)) := by
    intro q hq
    obtain ⟨s, hs, he⟩ := huhit q hq
    simpa only [he, R.left_inverse s hs.1] using hs
  have hvcoord : ∀ q ∈ W, IsStableHit incoming q (R.coordinate (v q)) := by
    intro q hq
    obtain ⟨s, hs, he⟩ := hvhit q hq
    simpa only [he, R.left_inverse s hs.1] using hs
  have huDomain : MapsTo u W R.coordinateDomain := by
    intro q hq
    obtain ⟨s, hs, he⟩ := huhit q hq
    rw [he]
    exact R.image_in_domain s hs.1
  have hvDomain : MapsTo v W R.coordinateDomain := by
    intro q hq
    obtain ⟨s, hs, he⟩ := hvhit q hq
    rw [he]
    exact R.image_in_domain s hs.1
  have hRcenter : R.parametrization 0 = γ 0 := by rw [hpR]; exact hcenter
  have hcoord0 : R.coordinate (γ 0) = 0 := by
    rw [← hRcenter]
    exact R.left_inverse 0 ⟨neg_neg_of_pos R.radius_pos, R.radius_pos⟩
  let D : LocalData W V := {
    parameters_open := hW
    zero_mem := hzW
    domain := Ω
    domain_open := hΩ
    field_smooth := hV
    crossSection := R
    section_in_domain := by
      intro q hq s hs
      rw [hpR]
      exact hdom₀ q (hWU₀ hq) s (hsub₂ (hinterval hs))
    transverse := by
      intro q hq s hs
      rw [hpR]
      exact htr₀ q (hWU₀ hq) s (hsub₂ (hinterval hs))
    outgoing := outgoing
    incoming := incoming
    outgoing_rate_pos := by
      intro q hq
      rw [(hratesR q hq).1]
      exact (hrates q (hU₀U (hWU₀ hq))).1
    incoming_rate_neg := by
      intro q hq
      rw [(hratesR q hq).2]
      exact (hrates q (hU₀U (hWU₀ hq))).2
    unstableCoordinate := fun q ↦ R.coordinate (u q)
    stableCoordinate := fun q ↦ R.coordinate (v q)
    unstable_hit := hucoord
    stable_hit := hvcoord
    unstable_zero := by rw [hu0, hcoord0]
    stable_zero := by rw [hv0, hcoord0] }
  refine ⟨W, D, hWU₀.trans hU₀U, rfl, hrR.trans (hrS₀.trans hr₁), hpR, hdR, hcR,
    heq, hrays, hratesR, href, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply hnoCross t
    rcases ht with ⟨s, hs, he⟩
    exact ⟨s, hinterval hs, (congrFun hpR s).symm.trans he⟩
  · exact R.coordinate_smooth.comp hu huDomain
  · exact R.coordinate_smooth.comp hv hvDomain
  · apply hu.congr
    intro q hq
    obtain ⟨s, hs, he⟩ := huhit q hq
    change R.parametrization (R.coordinate (u q)) = u q
    rw [he, R.left_inverse s hs.1]
  · apply hv.congr
    intro q hq
    obtain ⟨s, hs, he⟩ := hvhit q hq
    change R.parametrization (R.coordinate (v q)) = v q
    rw [he, R.left_inverse s hs.1]

end Hilbert16.SeparatrixGap
