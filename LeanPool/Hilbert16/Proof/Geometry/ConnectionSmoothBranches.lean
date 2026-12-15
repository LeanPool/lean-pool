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
public import LeanPool.Hilbert16.Proof.Geometry.IsolatedReferenceSection
public import LeanPool.Hilbert16.Proof.Geometry.ReferenceConnectionLocalSection
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionBranchesOnIsolatedSection

/-!
# Smooth physical intersections of continued connection branches

Source: §2.3, lines 232–250; PROOF_ROUTE Section 2, items 3–4.
DAG node: G05_ConnectionSmoothBranches. This is the remaining geometric construction
obligation, after the continuity-only restriction of the transverse section.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Continue the two labeled saddle branches to smooth physical section intersections.
The input section is already uniformly transverse and lies in the field domain. The
output may shorten it further to exclude other reference crossings. This is the analytic
obligation G05_ConnectionSmoothBranches; it does not assume `LocalData`, smooth scalar
hit coordinates, or the theorem `connectionLocalExistence`.

Source: §2.3 lines 232–250 and PROOF_ROUTE Section 2 items 3–4. This is the geometric
construction implicit in the source, expanded by an agent. Its proof inputs are
G09A_ParameterSaddleCharts and G09E_RegularSectionTransport.

Proof: Choose real continuous linear coordinates on the finite-dimensional parameter
space and the existing plane `Fin 2 → ℝ`, to apply G09A in its `Fin m → ℝ` and `ℝ × ℝ`
coordinates. Two nonzero eigenvectors for the opposite-sign eigenvalues are independent;
as the state dimension is two they give the required diagonalizing equivalence. Apply
G09A at `a` and `b`, and pull its conclusions back through these coordinate equivalences.
The equilibria are constant, and their derivatives are constant in the parameter, so
the eigendirections and rates can be fixed. Choose the signs of their unit eigenvectors
using the reference orbit's outgoing and incoming tails. The confinement
characterization in G09A puts these tails on the corresponding chart axes. The chart
derivative at the origin then gives the normalized limits of the physical tails.

Choose small balls around the two equilibria whose closures lie in the smooth state
domains and avoid a short central section. On each selected chart axis choose a nonzero
seed close enough that its whole asymptotic half-orbit stays in the corresponding ball,
uniformly for small parameters. This follows from the scalar exponential bound and
uniform control of the chart. The reference seed occurs at a finite negative time
`-Tminus` or positive time `Tplus`. Pick fixed strictly positive open time windows around
these travel times. The intervening compact reference arcs contain no zero of the
field; enclose them in compact regular corridors inside the original smooth domain.

The reference orbit is injective: a repeated point would, by ODE uniqueness, make it
periodic, contrary to its distinct limits. Its two tails approach the distinct
equilibria, which differ from its regular central point. A sufficiently short closed
subinterval of the section therefore avoids both tails and the compact remainder of
the reference orbit away from a small neighborhood of time zero. In that neighborhood,
transversality gives a unique crossing by a flow box. This proves that the shortened
section has exactly the reference crossing, and supplies the compact separation needed
to exclude extra crossings under perturbation. Keep the original parametrization and
inverse coordinate, shortening only the positive interval radius. Continuity makes the
field transverse on this entire shorter section for all sufficiently small parameters.

G09A gives smooth starting points on transverse seed sections of the two selected
branches. G09E transports them along the compact regular pieces to the shortened central
section, using the reversed field for the stable side. Its hitting times and physical
intersection points are smooth. Shrink the common parameter neighborhood so times lie
in the selected windows, transported paths remain in the corridors, and no other
central section hit occurs. Concatenate each local asymptotic half-orbit with its
finite transport, shift time so the central hit is at zero, and reverse time back on
the stable side. ODE uniqueness identifies the pieces at their join. They satisfy
the original-field `IsIntegralCurveOn` equations on `Iic 0` and `Ici 0`, respectively.
Their limits, normalized rays, local ball confinement, corridor membership and absence
of other crossings give the two existential `IsUnstableHit`/`IsStableHit` witnesses.
Retain the smoothly transported physical points as u and v, with u(0)=v(0)=gamma(0).
Keep the original field domain Ω: all balls, corridors and transported paths lie in it.
Choose total extensions of u and v arbitrarily outside the neighborhood; no smoothness
or ODE assertion concerns those extensions. The conversion to signed coordinates and
construction of LocalData are separate proved steps in connectionLocalExistence.

Zero-dimensional parameter spaces are allowed. The section can have either orientation.
Only its radius is shortened; its parametrization and coordinate remain unchanged.
This statement does not include uniqueness of arbitrary certified perturbed hits.
-/
theorem connectionSmoothBranches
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
        (deriv S.parametrization s) 1 * V q (S.parametrization s) 0 ≠ 0) :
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
      (∀ t : ℝ, γ t ∈ R.image → t = 0) ∧
      ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ v W ∧
      u 0 = γ 0 ∧ v 0 = γ 0 ∧
      (∀ q ∈ W, ∃ s : ℝ, IsUnstableHit outgoing q s ∧ u q = R.parametrization s) ∧
      (∀ q ∈ W, ∃ s : ℝ, IsStableHit incoming q s ∧ v q = R.parametrization s) := by
  let D : Set Plane := {z | (0, z) ∈ Ω}
  have hD : IsOpen D := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hV₀ : ContDiffOn ℝ ∞ (V 0) D :=
    hV.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz ↦ hz)
  have h0 : (0 : ℝ) ∈ Ioo (-S.radius) S.radius :=
    ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
  have htrans₀ : (deriv S.parametrization 0) 0 * V 0 (γ 0) 1 -
      (deriv S.parametrization 0) 1 * V 0 (γ 0) 0 ≠ 0 := by
    simpa only [hcenter] using htransverse 0 hzero 0 h0
  obtain ⟨hunique, δ, ρ, hδ, hρ, hlocal⟩ :=
    referenceConnectionLocalSection D hD (V 0) hV₀ a b hab γ hγ
      hγdomain hbackward hforward S hcenter htrans₀
  have ha : a ≠ γ 0 := by
    intro ha
    apply hγregular 0
    rw [← ha]
    exact (hequilibria 0 hzero).1
  have hb : b ≠ γ 0 := by
    intro hb
    apply hγregular 0
    rw [← hb]
    exact (hequilibria 0 hzero).2
  obtain ⟨r, hr, hrS, hnoCross⟩ :=
    isolatedReferenceSection γ S.parametrization hγ.continuous
      (S.parametrization_smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0))
      a b hbackward hforward ha hb hcenter hunique δ ρ S.radius hδ hρ
      S.radius_pos hlocal
  let S₀ := S.shorten r hr hrS
  have hsub : Ioo (-S₀.radius) S₀.radius ⊆ Ioo (-S.radius) S.radius :=
    Ioo_subset_Ioo (neg_le_neg hrS) hrS
  obtain ⟨W, R, outgoing, incoming, u, v, hW, hW0, hWU, hRr, hRp, hRc,
      hout, hin, heq, hray, hlimA, hlimB, htimes, hu, hv, hu0, hv0, huhit, hvhit⟩ :=
    connectionBranchesOnIsolatedSection U hU hzero Ω hΩ V hV a b hab
      hends hequilibria hlinearization hsaddles γ hγ hγdomain hγregular
      hbackward hforward S₀ hcenter
      (fun q hq s hs ↦ hsection q hq s (hsub hs))
      (fun q hq s hs ↦ htransverse q hq s (hsub hs)) hnoCross
  refine ⟨W, R, outgoing, incoming, u, v, hW, hW0, hWU, hRr.trans hrS,
    hRp, hRc, hout, hin, heq, hray, hlimA, hlimB, htimes, ?_,
    hu, hv, hu0, hv0, huhit, hvhit⟩
  intro t ht
  apply hnoCross t
  rcases ht with ⟨s, hs, he⟩
  refine ⟨s, Ioo_subset_Ioo (neg_le_neg hRr) hRr hs, ?_⟩
  exact (congrFun hRp s).symm.trans he

end Hilbert16.SeparatrixGap
