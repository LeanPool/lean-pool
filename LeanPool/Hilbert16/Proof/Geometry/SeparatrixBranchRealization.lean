/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.PhysicalSeparatrixChoices
public import LeanPool.Hilbert16.Proof.Geometry.DividedAnchoredHalfFamilies
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixChoiceCompatibility

/-!
# Physical realization of divided connection data

Source: §2.3, lines 232–249; PROOF_ROUTE Section 2, items 3–4.
The divided family and its local data have already been constructed. This module
isolates the remaining geometric time-change and smooth-extension argument.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Convert the divided-field connection data into physical routes and smooth anchored
half-orbit families. Source: §2.3, lines 232–249, expanding the geometric construction
implicit in the Melnikov calculation; PROOF_ROUTE Section 2, items 3–4.

Proof: Parameterize the compact embedded reference arc by its given regular curve.
Its inverse is continuous on the closed image. Hence the curve parameters of gamma
tend to 0 and 1 at the two infinite ends. The one-sided derivative-as-slope limits,
normalized by their nonzero norms, identify the two ray limits in hlocal with the
normalized derivative at zero and its negative at one.

Use the local parameter saddle charts to shorten the branch tails inside closed balls
contained in the field domain. On the selected rays the scalar dynamics has one sign;
its exponential estimates confine all sufficiently small parameter tails in these
fixed balls. Finite-time smooth transport joins these tails to the section, uniformly
inside compact regular corridors. Enlarge the old regular corridors by compact pieces
of these finite passages as necessary. Shorten the section and shrink the parameter
neighborhood to preserve its unique reference crossing and the no-other-hit property.
These are finite shrinkings for a fixed T, and include T=0.

The time factor h=1+TZ is smooth, at least one, and bounded above on this common compact
union of tails and corridors. Choose divided half-orbits witnessing the two hits.
Their initial points are smooth because the supplied coordinate maps and the section
are smooth. Apply positiveTimeChange on each half-line with physical clock
integral_0^s 1/h(eta(u)) du. Its increasing inverse preserves spatial images, endpoint
limits, normalized rays and no-other-hit clauses. Choose physical travel windows around
the transformed reference durations and shrink parameters using finite-time continuity.
Multiply the endpoint rates by the positive endpoint value of h; the product derivative
at the equilibrium has no extra term since the vector field vanishes there. These
routes and the two reference hits form GapChoices, with the original parametrization
and signed coordinate and a radius no larger than the original one.

The transported hit coordinates are smooth. The proved physical hit uniqueness gives
their equality with the total selectors (GapChoices.unstableCoordinate_eq_of_hit and
stableCoordinate_eq_of_hit). Thus their smoothness transfers to the selectors.
Anchor the divided half-orbits at these points. Initial-value uniqueness identifies
eta(0,t) with gamma on the appropriate half-line. At any finite half-time, apply
smoothODEDependence on the intervening compact orbit segment to the smooth initial
section points. Uniqueness identifies its local smooth solution with the selected
half-orbits. At time zero, extend to the other side using a short local flow; choose
one such extension on the open solution domain, where uniqueness makes the local
choices agree. Extend arbitrarily outside that open domain. This yields ContDiffAt
also at zero, not merely relative smoothness on the closed half-line.

No uniform estimates at infinite time or as T tends to infinity are asserted. The
finite parameter type may be empty and either signed section orientation is allowed. -/
theorem separatrixBranchRealization {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (W : Set (I → ℝ)) (L : SeparatrixGap.LocalData W (D.dividedField T))
    (hlocal : L.domain ⊆ (univ ×ˢ D.domain) ∧
      L.crossSection.radius ≤ D.crossSection.radius ∧
      L.crossSection.parametrization = D.crossSection.parametrization ∧
      L.crossSection.coordinate = D.crossSection.coordinate ∧
      (∀ q ∈ W, L.outgoing.equilibrium q = D.pointMinus ∧
        L.incoming.equilibrium q = D.pointPlus) ∧
      (∀ q ∈ W,
        L.outgoing.ray q = L.outgoing.ray 0 ∧ L.incoming.ray q = L.incoming.ray 0) ∧
      Tendsto (fun t ↦ ‖D.gamma t - D.pointMinus‖⁻¹ • (D.gamma t - D.pointMinus))
        atBot (𝓝 (L.outgoing.ray 0)) ∧
      Tendsto (fun t ↦ ‖D.gamma t - D.pointPlus‖⁻¹ • (D.gamma t - D.pointPlus))
        atTop (𝓝 (L.incoming.ray 0)) ∧
      (∃ Tminus Tplus : ℝ,
        Tminus ∈ Ioo L.outgoing.timeMin L.outgoing.timeMax ∧
        Tplus ∈ Ioo L.incoming.timeMin L.incoming.timeMax ∧
        (∀ t ≤ -Tminus, D.gamma t ∈ Metric.ball D.pointMinus L.outgoing.radius) ∧
        (∀ t, Tplus ≤ t → D.gamma t ∈ Metric.ball D.pointPlus L.incoming.radius) ∧
        (∀ t ∈ Icc (-Tminus) 0, D.gamma t ∈ L.outgoing.corridor) ∧
        (∀ t ∈ Icc 0 Tplus, D.gamma t ∈ L.incoming.corridor)) ∧
      (∀ t : ℝ, D.gamma t ∈ L.crossSection.image → t = 0) ∧
      ContDiffOn ℝ ∞ L.unstableCoordinate W ∧
      ContDiffOn ℝ ∞ L.stableCoordinate W ∧
      (∀ q ∈ W, ∀ s : ℝ, SeparatrixGap.IsUnstableHit L.outgoing q s →
        s = L.unstableCoordinate q) ∧
      (∀ q ∈ W, ∀ s : ℝ, SeparatrixGap.IsStableHit L.incoming q s →
        s = L.stableCoordinate q)) :
    ∃ (C : GapChoices D T) (etaU etaS : (I → ℝ) → ℝ → Plane),
      (∀ q ∈ C.parameters,
        SeparatrixGap.IsUnstableHit C.outgoing q (C.unstableCoordinate q)) ∧
      (∀ q ∈ C.parameters,
        SeparatrixGap.IsStableHit C.incoming q (C.stableCoordinate q)) ∧
      (ContDiffOn ℝ ∞ C.unstableCoordinate C.parameters) ∧
      (ContDiffOn ℝ ∞ C.stableCoordinate C.parameters) ∧
      (∀ q ∈ C.parameters,
        IsIntegralCurveOn (etaU q) (fun _ ↦ D.dividedField T q) (Iic 0) ∧
        etaU q 0 = C.crossSection.parametrization (C.unstableCoordinate q) ∧
        (∀ t ≤ 0, etaU q t ∈ D.domain) ∧
        Tendsto (etaU q) atBot (𝓝 D.pointMinus)) ∧
      (∀ q ∈ C.parameters,
        IsIntegralCurveOn (etaS q) (fun _ ↦ D.dividedField T q) (Ici 0) ∧
        etaS q 0 = C.crossSection.parametrization (C.stableCoordinate q) ∧
        (∀ t, 0 ≤ t → etaS q t ∈ D.domain) ∧
        Tendsto (etaS q) atTop (𝓝 D.pointPlus)) ∧
      (∀ t ≤ 0, etaU 0 t = D.gamma t) ∧
      (∀ t, 0 ≤ t → etaS 0 t = D.gamma t) ∧
      (∀ q ∈ C.parameters, ∀ t ≤ 0,
        ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ etaU p.1 p.2) (q, t)) ∧
      (∀ q ∈ C.parameters, ∀ t, 0 ≤ t →
        ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ etaS p.1 p.2) (q, t)) := by
  have hlocalCopy := hlocal
  obtain ⟨hdom, _, hparam, _, hends, _, _, _, _, _, hu, hs, _, _⟩ := hlocalCopy
  obtain ⟨U, etaU, etaS, hU, hUzero, hUW, hou, hos, hru, hrs, hju, hjs⟩ :=
    dividedAnchoredHalfFamilies D T hT W L hdom hparam hends hu hs
  obtain ⟨C, hCU, hhitU, hhitS⟩ :=
    physicalSeparatrixChoices D T hT W L hlocal U hU hUzero hUW
  have hue : EqOn C.unstableCoordinate L.unstableCoordinate C.parameters :=
    fun q hq ↦ C.unstableCoordinate_eq_of_hit hq (hhitU q hq)
  have hse : EqOn C.stableCoordinate L.stableCoordinate C.parameters :=
    fun q hq ↦ C.stableCoordinate_eq_of_hit hq (hhitS q hq)
  refine ⟨C, etaU, etaS, ?_, ?_,
    (hu.mono (hCU.trans hUW)).congr hue, (hs.mono (hCU.trans hUW)).congr hse,
    ?_, ?_, hru, hrs, fun q hq ↦ hju q (hCU hq), fun q hq ↦ hjs q (hCU hq)⟩
  · intro q hq
    simpa only [hue hq] using hhitU q hq
  · intro q hq
    simpa only [hse hq] using hhitS q hq
  · intro q hq
    have h := hou q (hCU hq)
    refine ⟨h.1, ?_, h.2.2⟩
    simpa only [C.section_parametrization, hparam, hue hq] using h.2.1
  · intro q hq
    have h := hos q (hCU hq)
    refine ⟨h.1, ?_, h.2.2⟩
    simpa only [C.section_parametrization, hparam, hse hq] using h.2.1

end Hilbert16.Melnikov
