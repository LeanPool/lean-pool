/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionLocalExistence
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixHitUniqueness

/-!
# Smooth local gap data and uniqueness for a reference saddle connection

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3 lines 232–250,
expanded in `coord/PROOF_ROUTE.md`, Section 2 items 3–4.
DAG node: G05_ConnectionLocalData. This is the geometric construction needed by
G05_ConnectionDecoupling, independent of any preserving parameter subspace.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap

open Hilbert16Target (Plane)

/-- Construct smooth actual local section hits from a reference saddle connection,
with uniqueness among the hits certified by the selected branch routes.

Source: §2.3 lines 232–250 and PROOF_ROUTE Section 2 items 3–4. This is the geometric
part of G05_ConnectionDecoupling, using G09A_ParameterSaddleCharts and
G09E_RegularSectionTransport. It assumes no perturbed hits or preserving subspace.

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
of other crossings supply every field of `LocalData`. Composition with the smooth
signed coordinate yields the two smooth scalar coordinates. Subtraction makes the gap
smooth. Choose total extensions arbitrarily outside the neighborhood; nothing is
claimed about these extensions. At parameter zero both coordinates are zero.

For uniqueness, compare any certified unstable hit with the constructed one at the
same parameter. Both backward tails converge to the same equilibrium along the same
unit eigenray. Eventually they lie in the smaller saddle chart. The confinement
characterization puts both tails on the unstable axis, and the ray label selects the
same sign. The scalar field on that half-axis is nonzero. Two such trajectories
therefore share a point after a finite time shift: integrate the reciprocal of the
nonzero scalar speed between their two nonzero axis coordinates. Local ODE uniqueness
extends this equality along the common time interval through the regular corridors.
If the two central hitting times differed, the later hit trajectory would already
meet the section at a strictly negative time, contradicting its no-earlier-hit clause.
Thus the section points coincide. Applying its left inverse identifies their signed
coordinates. Reverse time for stable hits, using the no-later-hit clause. The time
comparison only concerns the two certified half-orbits, so no global return uniqueness
is assumed. Smoothness on the open field domain supplies local ODE uniqueness at every
point of the comparison; ball and corridor conditions keep the paths in that domain.

The parameter dimension may be zero. Fixed linearizations give constant rays after
labeling. Either orientation of the signed section is allowed. Shrinking its radius
is essential for transversality and exclusion of unrelated crossings; its given
parametrization and coordinate remain exactly the same.
-/
theorem connectionLocalData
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
    (htransverse : (deriv S.parametrization 0) 0 * V 0 (γ 0) 1 -
      (deriv S.parametrization 0) 1 * V 0 (γ 0) 0 ≠ 0) :
    ∃ (W : Set Q) (D : LocalData W V),
      W ⊆ U ∧ D.domain ⊆ Ω ∧
      D.crossSection.radius ≤ S.radius ∧
      D.crossSection.parametrization = S.parametrization ∧
      D.crossSection.coordinate = S.coordinate ∧
      (∀ q ∈ W, D.outgoing.equilibrium q = a ∧ D.incoming.equilibrium q = b) ∧
      (∀ q ∈ W,
        D.outgoing.ray q = D.outgoing.ray 0 ∧ D.incoming.ray q = D.incoming.ray 0) ∧
      Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atBot (𝓝 (D.outgoing.ray 0)) ∧
      Tendsto (fun t ↦ ‖γ t - b‖⁻¹ • (γ t - b)) atTop (𝓝 (D.incoming.ray 0)) ∧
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
      (∀ q ∈ W, ∀ s : ℝ, IsUnstableHit D.outgoing q s → s = D.unstableCoordinate q) ∧
      (∀ q ∈ W, ∀ s : ℝ, IsStableHit D.incoming q s → s = D.stableCoordinate q) := by
  obtain ⟨W, D, hWU, hDΩ, hradius, hparam, hcoord, hendsD, hrays, hbackray,
    hforwardray, htimes, hcross, husmooth, hssmooth⟩ :=
    connectionLocalExistence U hU hzero Ω hΩ V hV a b hab hends hequilibria
      hlinearization hsaddles γ hγ hγdomain hγregular hbackward hforward S hcenter htransverse
  refine ⟨W, D, hWU, hDΩ, hradius, hparam, hcoord, hendsD, hrays, hbackray,
    hforwardray, htimes, hcross, husmooth, hssmooth, ?_, ?_⟩
  · intro q hq s hs
    exact isUnstableHit_unique D.domain_open D.field_smooth D.outgoing q hq
      (D.outgoing_rate_pos q hq) hs (D.unstable_hit q hq)
  · intro q hq s hs
    exact isStableHit_unique D.domain_open D.field_smooth D.incoming q hq
      (D.incoming_rate_neg q hq) hs (D.stable_hit q hq)

end Hilbert16.SeparatrixGap
