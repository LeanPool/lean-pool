/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassage
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Proof.Analysis.TransverseSeparatrixSections
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Proof.Analysis.EmbeddedRegularTube
public import LeanPool.Hilbert16.Proof.Geometry.SignedSaddleSeedPassage
public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassageRestriction
public import LeanPool.Hilbert16.Proof.Geometry.SignedSectionRestriction

/-!
# Saddle tails and regular passages with varying endpoint rates

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2 lines 205–213,
§2.3 lines 232–250, and §2.4 lines 265–280; PROOF_ROUTE Section 2 items 3–5.
DAG node: `G11D_VaryingRateSeedPassages`.

This is the remaining analytic construction for varying-rate local connection data.
The existing BranchSeedPassage record separates the asymptotic saddle tail from the
finite regular transport. No new gap, orbit, or route definition is introduced.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Construct separate signed saddle tails and finite passages on an already isolated,
uniformly transverse section, keeping the prescribed eigenrays and varying rates.

Source: §2.2 lines 205–213; §2.3 lines 232–250; §2.4 lines 265–280, together with
PROOF_ROUTE Section 2 items 3–5. This is an agent expansion of the source's omitted
parameter construction, not an application of the fixed-linearization constructor.

Proof:

1. Identify Q with Fin m → ℝ and Plane with ℝ×ℝ by continuous linear equivalences.
At each endpoint the selected eigenvector is nonzero by its unit norm. Its eigenvalue
and the given opposite-sign eigenvalue are distinct, hence their eigenvectors are
independent and diagonalize the two-dimensional spatial derivative. Apply
parameter_saddle_charts at each fixed equilibrium and transfer the charts back to
physical coordinates. Restrict to a common open parameter ball with compact closure
inside the chart domains and U. The positive chart rate at a equals lambda and the
negative chart rate at b equals kappa: in a two-dimensional saddle each sign occurs
in a unique simple eigenspace. The theorem's rates need not be constant.

2. Orient the selected physical axes at parameter zero to match ra and rb. For all
nearby parameters their normalized tangent vectors lie in the same respective simple
eigenlines as the prescribed constant unit rays. These continuous normalized tangents
therefore take values in {ra,-ra} or {rb,-rb}; after restricting to a connected ball,
the orientation at zero fixes the sign everywhere. The first-order expansion of each
chart on a half-axis then gives exactly the prescribed normalized displacement limit.

3. Choose small positive endpoint balls uniformly inside the field slices and disjoint
from a short closed central section patch. This is possible because the central point
is regular and neither endpoint is. On the compact parameter ball, continuity of the
charts places sufficiently short axis segments inside the balls. The uniform scalar
contraction estimate confines nonzero unstable seeds for negative time and stable
seeds for positive time; uniqueness prevents finite-time arrival at zero. The reference
limits eventually put the entire two reference tails in the smaller chart images.
The confinement characterization identifies their axes, and the given normalized-ray
limits identify their half-axis signs. Choose transverse seed sections at sufficiently
large reference times -Tminus and Tplus. The implicit-intersection theorem continues
these seeds smoothly on the same half-axes, uniformly within the confined segments.

4. Enclose each compact regular reference transport arc in a compact corridor inside
the original open domain, using a slightly longer regular arc and compact thickening.
Continuity retains domain membership and regularity on a common parameter neighborhood.
Apply localPassage to V for outgoing transport and -V for incoming transport, composing
with the smooth seed coordinates. Choose fixed positive open time windows around the
reference travel times and restrict parameters to keep flight times in these windows
and paths in the corridors. For the no-earlier-hit conclusion choose a CLOSED central
patch strictly inside the original S interval. The hypothesis hnoCross excludes all
its reference hits before the endpoint, so LocalPassage's entire-closed-patch avoidance
clause applies. Then choose a smaller OPEN output interval inside this closed patch
and shrink parameters to retain both hits there. This excludes extra hits even outside
the small implicit-function chart. The regular embedded tube provides an equivalent
physical-time coordinate argument on the finite segment; it asserts no global flow.

5. If the actual flight time is T and the seed is zeta(0), translate the saddle
half-orbit to tail(t)=zeta(t+T) on t≤-T and the finite flow to passage(t)=eta(t+T)
on [-T,0]. On the stable side reverse the chart trajectory first, so BOTH pieces solve
-V on these backward intervals. The chain rule gives the signed ODEs, and equality at
-T is the common seed. Translation preserves the equilibrium/ray limits, ball bounds
and nonvanishing; the finite passage gives corridor membership and section avoidance.
These are the separate BranchSeedPassage fields; concatenation is not assumed here.
At parameter zero uniqueness identifies the pieces with the corresponding translates
of the reference gamma. Retain Tminus,Tplus and the original reference certificates.

6. Take the output section to be S.shorten at the final positive radius, preserving
its parametrization, coordinateDomain and coordinate exactly. Define each BranchRoute
with equilibrium a or b, ray ra or rb and rate lambda or kappa, respectively. Their
continuity, unit norm, eigenvector and opposite-eigenvalue fields are the supplied
hypotheses restricted to the common neighborhood. The selected balls, corridors and
windows give the remaining fields. Smooth seed transport gives physical endpoints
u,v with u(0)=v(0)=gamma(0), and the crossing coordinates give the stated separate-piece
witnesses. No signed-coordinate smoothness or assembled LocalData is part of this
conclusion. Constant-rate and zero-dimensional parameter cases are included.
-/
theorem varyingRateSeedPassages
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (Ω : Set (Q × Plane)) (hΩ : IsOpen Ω)
    (V : Q → Plane → Plane)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (a b : Plane) (_hab : a ≠ b)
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
    (hsection : ∀ q ∈ U, ∀ s ∈ Ioo (-S.radius) S.radius,
      (q, S.parametrization s) ∈ Ω)
    (htransverse : ∀ q ∈ U, ∀ s ∈ Ioo (-S.radius) S.radius,
      (deriv S.parametrization s) 0 * V q (S.parametrization s) 1 -
        (deriv S.parametrization s) 1 * V q (S.parametrization s) 0 ≠ 0)
    (hnoCross : ∀ t : ℝ, γ t ∈ S.image → t = 0) :
    ∃ (W : Set Q) (R : SignedSection) (outgoing incoming : BranchRoute W V Ω R)
      (u v : Q → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧
      R.radius ≤ S.radius ∧ R.parametrization = S.parametrization ∧
      R.coordinateDomain = S.coordinateDomain ∧ R.coordinate = S.coordinate ∧
      (∀ q ∈ W, outgoing.equilibrium q = a ∧ incoming.equilibrium q = b) ∧
      (∀ q ∈ W, outgoing.ray q = ra ∧ incoming.ray q = rb) ∧
      (∀ q ∈ W, outgoing.rate q = lambda q ∧ incoming.rate q = kappa q) ∧
      (∃ Tminus Tplus : ℝ,
        Tminus ∈ Ioo outgoing.timeMin outgoing.timeMax ∧
        Tplus ∈ Ioo incoming.timeMin incoming.timeMax ∧
        (∀ t ≤ -Tminus, γ t ∈ Metric.ball a outgoing.radius) ∧
        (∀ t, Tplus ≤ t → γ t ∈ Metric.ball b incoming.radius) ∧
        (∀ t ∈ Icc (-Tminus) 0, γ t ∈ outgoing.corridor) ∧
        (∀ t ∈ Icc 0 Tplus, γ t ∈ incoming.corridor)) ∧
      ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ v W ∧
      u 0 = γ 0 ∧ v 0 = γ 0 ∧
      (∀ q ∈ W, ∃ s : ℝ, Nonempty (BranchSeedPassage outgoing q s 1) ∧
        u q = R.parametrization s) ∧
      (∀ q ∈ W, ∃ s : ℝ, Nonempty (BranchSeedPassage incoming q s (-1)) ∧
        v q = R.parametrization s) := by
  obtain ⟨W₁, R₁, B₁, u, hW₁, hz₁, hWU₁, hr₁, hp₁, hd₁, hc₁,
      he₁, hray₁, hrate₁, ⟨T₁, hT₁, htail₁, hcorr₁⟩, hu, hu0, huPieces⟩ :=
    signedSaddleSeedPassage U hU hzero Ω hΩ V hV 1 (Or.inl rfl) a
      (fun q hq ↦ (hends q hq).1) (fun q hq ↦ (hequilibria q hq).1)
      ra hunit.1 lambda hlambda (by simpa only [one_mul] using fun q hq ↦ (hrates q hq).1)
      (fun q hq ↦ (heigenvectors q hq).1) (fun q hq ↦ (hopposite q hq).1)
      γ (by simpa only [one_smul] using hγ) hγdomain hγregular
      hbackward hbackwardRay S hcenter hsection htransverse
      (fun t ht hh ↦ (ne_of_lt ht) (hnoCross t hh))
  have hreverse : IsIntegralCurve (fun t ↦ γ (-t)) (fun _ z ↦ (-1 : ℝ) • V 0 z) := by
    intro t
    simpa only [Function.comp_def, neg_one_smul] using
      (hγ (-t)).scomp t (hasDerivAt_id t).neg
  obtain ⟨W₂, R₂, B₂, v, hW₂, hz₂, hWU₂, hr₂, hp₂, hd₂, hc₂,
      he₂, hray₂, hrate₂, ⟨T₂, hT₂, htail₂, hcorr₂⟩, hv, hv0, hvPieces⟩ :=
    signedSaddleSeedPassage U hU hzero Ω hΩ V hV (-1) (Or.inr rfl) b
      (fun q hq ↦ (hends q hq).2) (fun q hq ↦ (hequilibria q hq).2)
      rb hunit.2 kappa hkappa
      (by intro q hq; simpa only [neg_one_mul, neg_pos] using (hrates q hq).2)
      (fun q hq ↦ (heigenvectors q hq).2) (fun q hq ↦ (hopposite q hq).2)
      (fun t ↦ γ (-t)) hreverse (fun t ↦ hγdomain (-t)) (fun t ↦ hγregular (-t))
      (hforward.comp tendsto_neg_atBot_atTop)
      (hforwardRay.comp tendsto_neg_atBot_atTop)
      S (by simpa only [neg_zero] using hcenter) hsection htransverse
      (by intro t ht hh; have he := hnoCross (-t) hh; linarith)
  have hvzero : v 0 = γ 0 := by simpa only [neg_zero] using hv0
  let r := min R₁.radius R₂.radius
  have hr : 0 < r := lt_min R₁.radius_pos R₂.radius_pos
  let R := S.shorten r hr ((min_le_left _ _).trans hr₁)
  have hpR₁ : R.parametrization = R₁.parametrization := hp₁.symm
  have hpR₂ : R.parametrization = R₂.parametrization := hp₂.symm
  have himage₁ : R.image ⊆ R₁.image :=
    SignedSection.image_subset_of_radius_le (min_le_left _ _) hpR₁
  have himage₂ : R.image ⊆ R₂.image :=
    SignedSection.image_subset_of_radius_le (min_le_right _ _) hpR₂
  have huc := R₁.eventually_coordinate_mem u
    (hu.continuousOn.continuousAt (hW₁.mem_nhds hz₁))
    (hu0.trans (hcenter.symm.trans (congrFun hp₁ 0).symm)) r hr
  have hvc := R₂.eventually_coordinate_mem v
    (hv.continuousOn.continuousAt (hW₂.mem_nhds hz₂))
    (hvzero.trans (hcenter.symm.trans (congrFun hp₂ 0).symm)) r hr
  have hgood : ∀ᶠ q in 𝓝 (0 : Q), q ∈ W₁ ∧ q ∈ W₂ ∧
      R₁.coordinate (u q) ∈ Ioo (-r) r ∧ R₂.coordinate (v q) ∈ Ioo (-r) r := by
    filter_upwards [hW₁.mem_nhds hz₁, hW₂.mem_nhds hz₂, huc, hvc] with q hq₁ hq₂ hqu hqv
    exact ⟨hq₁, hq₂, hqu, hqv⟩
  obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.mp hgood
  have hWW₁ : W ⊆ W₁ := fun q hq ↦ (hWsub hq).1
  have hWW₂ : W ⊆ W₂ := fun q hq ↦ (hWsub hq).2.1
  let outgoing := B₁.restrictSection hWW₁ himage₁
  let incoming := B₂.restrictSection hWW₂ himage₂
  refine ⟨W, R, outgoing, incoming, u, v, hW, hzW, hWW₁.trans hWU₁,
    (min_le_left _ _).trans hr₁, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    hu.mono hWW₁, hv.mono hWW₂, hu0, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨he₁ q (hWW₁ hq), he₂ q (hWW₂ hq)⟩
  · intro q hq
    exact ⟨hray₁ q (hWW₁ hq), hray₂ q (hWW₂ hq)⟩
  · intro q hq
    exact ⟨hrate₁ q (hWW₁ hq), hrate₂ q (hWW₂ hq)⟩
  · refine ⟨T₁, T₂, hT₁, hT₂, htail₁, ?_, hcorr₁, ?_⟩
    · intro t ht
      change γ t ∈ Metric.ball b B₂.radius
      simpa only [neg_neg] using htail₂ (-t) (by linarith)
    · intro t ht
      change γ t ∈ B₂.corridor
      simpa only [neg_neg] using hcorr₂ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simpa only [neg_zero] using hv0
  · intro q hq
    obtain ⟨s, ⟨P⟩, he⟩ := huPieces q (hWW₁ hq)
    have hs : s ∈ Ioo (-R.radius) R.radius := by
      have hc := (hWsub hq).2.2.1
      rwa [he, R₁.left_inverse s P.coordinate_mem] at hc
    exact ⟨s, ⟨P.restrictSection B₁ hWW₁ himage₁ hpR₁ hs⟩,
      he.trans (congrFun hpR₁ s).symm⟩
  · intro q hq
    obtain ⟨s, ⟨P⟩, he⟩ := hvPieces q (hWW₂ hq)
    have hs : s ∈ Ioo (-R.radius) R.radius := by
      have hc := (hWsub hq).2.2.2
      rwa [he, R₂.left_inverse s P.coordinate_mem] at hc
    exact ⟨s, ⟨P.restrictSection B₂ hWW₂ himage₂ hpR₂ hs⟩,
      he.trans (congrFun hpR₂ s).symm⟩

end Hilbert16.SeparatrixGap
