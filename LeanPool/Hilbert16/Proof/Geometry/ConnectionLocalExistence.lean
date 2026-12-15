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
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionSmoothBranches

/-!
# Construction of smooth local connection data

Source: §2.3 lines 232–250 and PROOF_ROUTE Section 2 items 3–4.
DAG node: G05_ConnectionLocalExistence. This is the existence part of
G05_ConnectionLocalData; uniqueness of arbitrary certified hits is a separate result.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Construct the section, branch routes, actual hits and smooth coordinates of a
reference heteroclinic connection, retaining the reference geometry and fixed rays.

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
of other crossings supply every field of `LocalData`. Composition with the smooth
signed coordinate yields the two smooth scalar coordinates. Subtraction makes the gap
smooth. Choose total extensions arbitrarily outside the neighborhood; nothing is
claimed about these extensions. At parameter zero both coordinates are zero.

Zero-dimensional parameter spaces are allowed. The section can have either orientation.
Only its radius is shortened; its parametrization and coordinate remain unchanged.
This statement does not include uniqueness of arbitrary certified perturbed hits.
-/
theorem connectionLocalExistence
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
      ContDiffOn ℝ ∞ D.stableCoordinate W := by
  obtain ⟨U₀, S₀, hU₀, hz₀, hU₀U, hr₀, hp₀, hc₀, hdom₀, htr₀⟩ :=
    S.uniformlyTransverse U hU hzero Ω hΩ V hV
      (by simpa only [hcenter] using hγdomain 0)
      (by simpa only [hcenter] using htransverse)
  have hcenter₀ : S₀.parametrization 0 = γ 0 := by rw [hp₀, hcenter]
  obtain ⟨W, R, outgoing, incoming, u, v, hW, hzW, hWU₀, hr, hp, hc,
    houtpos, hinneg, heq, hrays, hbackray, hforwardray, htimes, hcross,
    hu, hv, hu0, hv0, huhit, hvhit⟩ :=
    connectionSmoothBranches U₀ hU₀ hz₀ Ω hΩ V hV a b hab
      (fun q hq ↦ hends q (hU₀U hq)) (fun q hq ↦ hequilibria q (hU₀U hq))
      (fun q hq ↦ hlinearization q (hU₀U hq)) hsaddles γ hγ hγdomain hγregular
      hbackward hforward S₀ hcenter₀ hdom₀ htr₀
  have hinterval : Ioo (-R.radius) R.radius ⊆ Ioo (-S₀.radius) S₀.radius :=
    Ioo_subset_Ioo (neg_le_neg hr) hr
  have hRcenter : R.parametrization 0 = γ 0 := by rw [hp, hcenter₀]
  have hR0 : (0 : ℝ) ∈ Ioo (-R.radius) R.radius :=
    ⟨neg_neg_of_pos R.radius_pos, R.radius_pos⟩
  have hcoord0 : R.coordinate (γ 0) = 0 := by
    rw [← hRcenter]
    exact R.left_inverse 0 hR0
  have hucoord : ∀ q ∈ W, IsUnstableHit outgoing q (R.coordinate (u q)) := by
    intro q hq
    obtain ⟨s, hs, hpoint⟩ := huhit q hq
    simpa only [hpoint, R.left_inverse s hs.1] using hs
  have hvcoord : ∀ q ∈ W, IsStableHit incoming q (R.coordinate (v q)) := by
    intro q hq
    obtain ⟨s, hs, hpoint⟩ := hvhit q hq
    simpa only [hpoint, R.left_inverse s hs.1] using hs
  have huDomain : MapsTo u W R.coordinateDomain := by
    intro q hq
    obtain ⟨s, hs, hpoint⟩ := huhit q hq
    rw [hpoint]
    exact R.image_in_domain s hs.1
  have hvDomain : MapsTo v W R.coordinateDomain := by
    intro q hq
    obtain ⟨s, hs, hpoint⟩ := hvhit q hq
    rw [hpoint]
    exact R.image_in_domain s hs.1
  let D : LocalData W V := {
    parameters_open := hW
    zero_mem := hzW
    domain := Ω
    domain_open := hΩ
    field_smooth := hV
    crossSection := R
    section_in_domain := by
      intro q hq s hs
      rw [hp]
      exact hdom₀ q (hWU₀ hq) s (hinterval hs)
    transverse := by
      intro q hq s hs
      rw [hp]
      exact htr₀ q (hWU₀ hq) s (hinterval hs)
    outgoing := outgoing
    incoming := incoming
    outgoing_rate_pos := houtpos
    incoming_rate_neg := hinneg
    unstableCoordinate := fun q ↦ R.coordinate (u q)
    stableCoordinate := fun q ↦ R.coordinate (v q)
    unstable_hit := hucoord
    stable_hit := hvcoord
    unstable_zero := by rw [hu0, hcoord0]
    stable_zero := by rw [hv0, hcoord0] }
  refine ⟨W, D, hWU₀.trans hU₀U, Subset.rfl, hr.trans hr₀, hp.trans hp₀,
    hc.trans hc₀, heq, hrays, hbackray, hforwardray, htimes, hcross, ?_, ?_⟩
  · exact R.coordinate_smooth.comp hu huDomain
  · exact R.coordinate_smooth.comp hv hvDomain

end Hilbert16.SeparatrixGap
