/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionBranchSeedPassages
public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassageHits

/-! # Connection Branches On Isolated Section -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Continue both labeled saddle branches to an already isolated reference section.
The section may be shortened further, preserving its coordinate functions, and the
parameter neighborhood may be restricted. DAG node: G05_ConnectionBranchesOnIsolatedSection.

Source: §2.3 lines 232–250 and PROOF_ROUTE Section 2 items 3–4. This is the source's
implicit geometric construction, expanded by an agent. Its inputs are saddle charts
G09A and regular transport G09E; it does not assume the parent theorem or LocalData.

Proof: identify Q with Fin m → R and Plane with R×R by continuous linear equivalences.
Opposite-sign eigenvalues give independent eigenvectors, hence a diagonalizing basis
in dimension two. Apply G09A at each fixed equilibrium. Its confinement characterization
puts the corresponding entire reference tail on the correct axis. Normalize the physical
axis tangent and choose its sign from that tail. Because the physical linearizations are
constant, the rates and unit rays can be kept constant. Differentiability of the charts
at zero gives the normalized reference tail limits and those of the continued branches.

Choose endpoint balls inside the original field domain and disjoint from a compact
central patch of the section. On the chosen axes take sufficiently small nonzero seeds;
the scalar exponential estimate and uniform continuity of the charts confine their
entire asymptotic half-orbits to these balls. Choose the seeds at reference times -Tminus
and Tplus with both travel times positive. The two intervening regular compact arcs
admit compact corridors inside the original domain, uniformly regular for nearby
parameters. Enlarge their travel times to fixed positive open windows.

Take transverse seed sections through the chosen reference seeds. G09A's local section
clause gives smooth continued seed points. G09E transports these to the central section,
using -V for the stable side. Choose a closed central section interval strictly inside
the supplied interval, then an even smaller positive radius for the output section.
The no-crossing hypothesis ensures the closed patch avoids both compact reference arcs
before the endpoint. It also avoids both asymptotic tails, by choosing it near gamma(0),
which differs from either equilibrium. Apply G09E.no_earlier_hit with this closed patch,
and shrink the parameter neighborhood until the transported hit lies in the smaller
output interval. Compact separation excludes hits away from the final time window;
transversality gives uniqueness inside it. Balls and compact corridors can be chosen
with margins so these exclusions persist. This uses only a compact subinterval of the
supplied section, never its arbitrary total extension or its interval boundary.

Concatenate each axis half-orbit with its finite transport at the seed. ODE uniqueness
identifies the derivatives at the join. Shift the hit to time zero, and reverse time back
on the stable side. The resulting curves solve the original field on Iic 0 and Ici 0.
The local bounds give nonzero confined tails, the finite passage gives corridor membership
and the travel windows, and the preceding exclusion gives the no-other-hit clauses.
Retain the smooth physical hit functions u,v. Reference uniqueness gives their values
at zero. Intersect all parameter neighborhoods. The fixed equilibrium functions, constant
unit eigenrays, fixed eigenvalues, chosen balls, corridors and time windows form BranchRoute.
No uniform completeness or global flow is claimed. Zero-dimensional Q is allowed.
-/
theorem connectionBranchesOnIsolatedSection
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (Ω : Set (Q × Plane)) (hΩ : IsOpen Ω)
    (V : Q → Plane → Plane)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (a b : Plane) (hab : a ≠ b)
    (hends : ∀ q ∈ U, (q, a) ∈ Ω ∧ (q, b) ∈ Ω)
    (hequilibria : ∀ q ∈ U, V q a = 0 ∧ V q b = 0)
    (hlinearization : ∀ q ∈ U,
      fderiv ℝ (V q) a = fderiv ℝ (V 0) a ∧
      fderiv ℝ (V q) b = fderiv ℝ (V 0) b)
    (hsaddles : ∀ p ∈ ({a, b} : Set Plane), ∃ mu lam : ℝ,
      mu < 0 ∧ 0 < lam ∧
      Module.End.HasEigenvalue (fderiv ℝ (V 0) p).toLinearMap mu ∧
      Module.End.HasEigenvalue (fderiv ℝ (V 0) p).toLinearMap lam)
    (γ : ℝ → Plane) (hγ : IsIntegralCurve γ (fun _ ↦ V 0))
    (hγdomain : ∀ t : ℝ, (0, γ t) ∈ Ω)
    (hγregular : ∀ t : ℝ, V 0 (γ t) ≠ 0)
    (hbackward : Tendsto γ atBot (𝓝 a)) (hforward : Tendsto γ atTop (𝓝 b))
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
      R.coordinate = S.coordinate ∧
      (∀ q ∈ W, 0 < outgoing.rate q) ∧ (∀ q ∈ W, incoming.rate q < 0) ∧
      (∀ q ∈ W, outgoing.equilibrium q = a ∧ incoming.equilibrium q = b) ∧
      (∀ q ∈ W, outgoing.ray q = outgoing.ray 0 ∧ incoming.ray q = incoming.ray 0) ∧
      Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atBot (𝓝 (outgoing.ray 0)) ∧
      Tendsto (fun t ↦ ‖γ t - b‖⁻¹ • (γ t - b)) atTop (𝓝 (incoming.ray 0)) ∧
      (∃ Tminus Tplus : ℝ,
        Tminus ∈ Ioo outgoing.timeMin outgoing.timeMax ∧
        Tplus ∈ Ioo incoming.timeMin incoming.timeMax ∧
        (∀ t ≤ -Tminus, γ t ∈ Metric.ball a outgoing.radius) ∧
        (∀ t, Tplus ≤ t → γ t ∈ Metric.ball b incoming.radius) ∧
        (∀ t ∈ Icc (-Tminus) 0, γ t ∈ outgoing.corridor) ∧
        (∀ t ∈ Icc 0 Tplus, γ t ∈ incoming.corridor)) ∧
      ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ v W ∧
      u 0 = γ 0 ∧ v 0 = γ 0 ∧
      (∀ q ∈ W, ∃ s : ℝ, IsUnstableHit outgoing q s ∧ u q = R.parametrization s) ∧
      (∀ q ∈ W, ∃ s : ℝ, IsStableHit incoming q s ∧ v q = R.parametrization s) := by
  obtain ⟨W, R, outgoing, incoming, u, v, hW, hzeroW, hWU, hrad, hparam, hcoord,
    hout, hin, heq, hrays, hback, hforwardRay, href, hu, hv, hu0, hv0, huPieces, hvPieces⟩ :=
    connectionBranchSeedPassages U hU hzero Ω hΩ V hV a b hab hends hequilibria
      hlinearization hsaddles γ hγ hγdomain hγregular hbackward hforward S hcenter
      hsection htransverse hnoCross
  refine ⟨W, R, outgoing, incoming, u, v, hW, hzeroW, hWU, hrad, hparam, hcoord,
    hout, hin, heq, hrays, hback, hforwardRay, href, hu, hv, hu0, hv0, ?_, ?_⟩
  · intro q hq
    obtain ⟨s, ⟨D⟩, hs⟩ := huPieces q hq
    exact ⟨s, (branchSeedPassageHits outgoing q hq s 1 D).1 rfl, hs⟩
  · intro q hq
    obtain ⟨s, ⟨D⟩, hs⟩ := hvPieces q hq
    exact ⟨s, (branchSeedPassageHits incoming q hq s (-1) D).2 rfl, hs⟩

end Hilbert16.SeparatrixGap
