/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionLocalData
public import LeanPool.Hilbert16.Proof.Analysis.SubspaceDerivative

/-!
# A persisting connection has zero geometric splitting on the preserving subspace

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, line 232,
with the actual geometric gap of lines 239–250. DAG node: `G05_ConnectionDecoupling`.
The parameter-dependent separatrices and regular passages follow the expansion in
`coord/PROOF_ROUTE.md`, Section 2, items 3–4.

This statement constructs `SeparatrixGap.LocalData` from a reference ODE connection.
In particular, neither existence nor smoothness of the perturbed section hits is an
input. The full vector field agrees on the reference orbit only for parameters in the
specified linear subspace. The conclusion concerns the gap on that subspace and its
derivative at zero; it does not assert nonlinear independence away from the subspace.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap

open Hilbert16Target (Plane)

/-- If a smooth field family preserves a reference saddle connection for parameters
in a linear subspace, its actual local section gap vanishes on that subspace and its
derivative annihilates the subspace.

Source: §2.3, line 232 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
the geometric meaning of the gap is at lines 239–250. This is the explicit analytic
bridge in DAG node `G05_ConnectionDecoupling`, using `G09A_ParameterSaddleCharts` and
`G09E_RegularSectionTransport` as proof obligations.

The raw hypotheses specify a jointly smooth family on an open parameter/state domain,
two distinct fixed equilibria with unchanged hyperbolic linearizations, and a complete
regular reference orbit from `a` to `b`. The signed section `S` is transverse at its
origin. The output may shorten its interval while retaining exactly its parametrization
and coordinate function. The output includes reference tail/corridor witnesses and
constant labeled eigenrays, tying the new data to the given orbit. Its parameter
neighborhood is open and contains zero by the fields of `LocalData`.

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

For `q` in the preserving subspace, the assumed equality of the vector fields on the
entire reference orbit shows that this same orbit solves the equation for `V q`.
Its tails are confined to the same saddle neighborhoods and approach the same labeled
rays. The local stable/unstable characterization from G09A identifies these tails with
the selected continued branches; finite-time initial-value uniqueness alone would
not establish this asymptotic identification. Uniqueness of local transport in G09E,
and the no-other-crossing conditions, identify both central intersections with `γ 0`.
The section coordinate of that point is zero, so both coordinates and their gap vanish.

Finally, for `v ∈ L`, every `t • v` belongs to `L`, and continuity puts `t • v` in
the open output neighborhood for all sufficiently small `t`. Thus the scalar map
`t ↦ D.gap (t • v)` agrees near zero with the constant zero map.
`HasDerivAt.congr_of_eventuallyEq` gives its zero derivative. Smoothness on the open
neighborhood makes `D.gap` differentiable at zero; the chain rule identifies the same
derivative with `fderiv ℝ D.gap 0 v`. Uniqueness of derivatives proves annihilation.
This includes `v = 0`, the zero subspace, the full subspace, and parameter dimension zero.
-/
theorem connectionDecoupling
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
      (deriv S.parametrization 0) 1 * V 0 (γ 0) 0 ≠ 0)
    (L : Submodule ℝ Q)
    (hpreserved : ∀ q ∈ U, q ∈ L → ∀ t : ℝ, V q (γ t) = V 0 (γ t)) :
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
      ContDiffOn ℝ ∞ D.gap W ∧
      (∀ q ∈ W, q ∈ L → D.unstableCoordinate q = 0 ∧ D.stableCoordinate q = 0) ∧
      (∀ q ∈ W, q ∈ L → D.gap q = 0) ∧
      (∀ v ∈ L, HasDerivAt (fun t : ℝ ↦ D.gap (t • v)) 0 0) ∧
      (∀ v ∈ L, fderiv ℝ D.gap 0 v = 0) := by
  obtain ⟨W, D, hWU, hdomain, hradius, hparam, hcoord, heq, hray, hbackray,
    hforwardray, hroute, honly, hu, hs, hunique, hsunique⟩ :=
    connectionLocalData U hU hzero Ω hΩ V hV a b hab hends hequilibria hlinearization
      hsaddles γ hγ hγdomain hγregular hbackward hforward S hcenter htransverse
  have hcoordinates : ∀ q ∈ W, q ∈ L →
      D.unstableCoordinate q = 0 ∧ D.stableCoordinate q = 0 := by
    intro q hq hqL
    have hqU := hWU hq
    have hγq : IsIntegralCurve γ (fun _ ↦ V q) := by
      intro t
      change HasDerivAt γ (V q (γ t)) t
      rw [hpreserved q hqU hqL t]
      exact hγ t
    have ha : ∀ t, γ t ≠ a := by
      intro t ht
      apply hγregular t
      rw [ht]
      exact (hequilibria 0 hzero).1
    have hb : ∀ t, γ t ≠ b := by
      intro t ht
      apply hγregular t
      rw [ht]
      exact (hequilibria 0 hzero).2
    have hsec : γ 0 = D.crossSection.parametrization 0 := by
      rw [hparam, hcenter]
    have hinterval : (0 : ℝ) ∈ Ioo (-D.crossSection.radius) D.crossSection.radius :=
      ⟨neg_neg_of_pos D.crossSection.radius_pos, D.crossSection.radius_pos⟩
    obtain ⟨Tm, Tp, hTm, hTp, htaila, htailb, hcorra, hcorrb⟩ := hroute
    have huhit : IsUnstableHit D.outgoing q 0 := by
      refine ⟨hinterval, Tm, γ, hTm, hγq.isIntegralCurveOn _, hsec, ?_, ?_, ?_,
        hcorra, ?_⟩
      · simpa only [(heq q hq).1] using hbackward
      · simpa only [(heq q hq).1, (hray q hq).1] using hbackray
      · intro t ht
        simpa only [(heq q hq).1] using And.intro (htaila t ht) (ha t)
      · intro t ht hhit
        exact (ne_of_lt ht) (honly t hhit)
    have hshit : IsStableHit D.incoming q 0 := by
      refine ⟨hinterval, Tp, γ, hTp, hγq.isIntegralCurveOn _, hsec, ?_, ?_, ?_,
        hcorrb, ?_⟩
      · simpa only [(heq q hq).2] using hforward
      · simpa only [(heq q hq).2, (hray q hq).2] using hforwardray
      · intro t ht
        simpa only [(heq q hq).2] using And.intro (htailb t ht) (hb t)
      · intro t ht hhit
        exact (ne_of_gt ht) (honly t hhit)
    exact ⟨(hunique q hq 0 huhit).symm, (hsunique q hq 0 hshit).symm⟩
  have hgap : ContDiffOn ℝ ∞ D.gap W := hu.sub hs
  have hgapzero : ∀ q ∈ W, q ∈ L → D.gap q = 0 := by
    intro q hq hqL
    obtain ⟨huq, hsq⟩ := hcoordinates q hq hqL
    simp only [LocalData.gap, huq, hsq, sub_self]
  have hW : W ∈ 𝓝 (0 : Q) := D.parameters_open.mem_nhds D.zero_mem
  have hdiff : DifferentiableAt ℝ D.gap 0 :=
    (hgap.contDiffAt hW).differentiableAt (by simp)
  obtain ⟨hdirectional, hfderiv⟩ :=
    Hilbert16.derivative_zero_on_submodule hW D.gap hdiff L hgapzero
  exact ⟨W, D, hWU, hdomain, hradius, hparam, hcoord, heq, hray, hbackray,
    hforwardray, hroute, honly, hu, hs, hgap, hcoordinates, hgapzero, hdirectional, hfderiv⟩

end Hilbert16.SeparatrixGap
