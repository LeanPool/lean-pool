/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionDecoupling
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Paper.RegularSectionTransport
public import LeanPool.Hilbert16.Proof.Geometry.SectionNormalDerivative
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixNormalEquation
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointVariation

/-!
# First variation of actual separatrix intersections

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232 and
244–249; `coord/PROOF_ROUTE.md`, Section 2, item 3. DAG node G06A_SeparatrixFirstVariation.
The theorem supplies the analytic justification for differentiating the actual gap.
It constructs local choices rather than assuming the existence of perturbed hits.

The half-orbits below use the divided field, whose zero-parameter clock is exactly
the given `X0` clock. The selected gap still uses physical-field hits. The arbitrary
direction `v` formulation specializes to each parameter column by taking a coordinate
unit vector. Endpoint bounds use squared distance in the existing plane norm; this
is equivalent to squared regular arc coordinate, and is not a Melnikov measure density.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov

open Hilbert16Target (Plane)
open ConnectionData

/-- Actual local section hits are smooth, and their normal first variations satisfy
the scalar Melnikov equation with quadratic endpoint decay.

Source: §2.3, lines 232 and 244–249 (`lem:melnikov`); the ten proof steps in
G06A_SeparatrixFirstVariation expand the omitted branch and endpoint arguments.

`C` is constructed for the physical field `D.field T`. Its hit equivalences prove
both existence and uniqueness, so the explicit fallback in the gap definition is
unused on `C.parameters`. The functions `etaU` and `etaS` are actual divided-field
half-orbits through those same hits. Smoothness at each finite `(q,t)` is local;
there is no uniform bound on parameter derivatives at infinite time. Their total
extensions have no asserted trajectory properties on the opposite half-lines.

The functions `zU` and `zS` are explicitly Frechet derivatives of `F` along these
half-orbits, not independently supplied solutions of the variational equation.
For the coordinate direction `v = Pi.single b 1`, `forcing v t` reduces to
`dF_(gamma(t))(Y_b(gamma(t))) / (1 + T Z(gamma(t)))`. The coefficient `d` can have
either sign. The final clause gives equality of germs with other compatible choices
whose selectors are continuous at zero and are actual hits near zero.

Proof:

1. On `D.domain`, `h = 1 + T Z >= 1`. Thus the divided family is the smooth family
`V_q = X0 + sum_b q_b (Y_b/h)`. Since each `Y_b` and its first spatial derivative
vanish at both saddles, the endpoints and linearizations of `V_q` are fixed.
For the physical family the linearization is instead `h(p) DX0(p)`. Both families
have the same labeled eigendirections and saddle ratios.

2. Apply G05_ConnectionDecoupling to the divided family and preserving subspace
`{0}`. The supplied actual reference orbit, regular arc and transverse section
satisfy its hypotheses. It yields smooth actual hit coordinates on a common open
neighborhood of zero and a shorter central section with the same parametrization
and signed coordinate. No nonzero parameter direction is asserted to preserve the
connection. The reference coordinates both vanish.

3. G09A characterizes confined asymptotic tails as the local invariant branches.
The normalized displacement ray selects the correct half of each branch; the
incoming ray is the negative normalized derivative of the closed arc at 1.
Along either nonzero branch the scalar speed is nonzero. Integrating its reciprocal
identifies two tails after a time shift. ODE uniqueness continues this identity
through the finite corridors. If the two central hitting times differed, the later
one would violate the no-other-hit condition. G09E supplies the smooth finite
transport and its local uniqueness. Consequently the local actual hit coordinates
are unique, and the unique-hit selectors agree with the smooth coordinates.

4. Enclose the local tails and regular passages in a compact thickening in the
field domain. At fixed finite `T`, the positive function `h` is bounded above and
below there. G06A_PositiveTimeChange, with physical time
`t(s) = integral_0^s 1/h(eta(u)) du`, transfers each divided half-orbit to the
physical field. The clock is increasing, onto the corresponding half-line, and
preserves rays, limits and section intersections. Choose physical travel windows
around the transformed reference times, and shrink the parameter neighborhood
using finite-time clock continuity. These choices give `C : GapChoices D T` and
the hit equivalences for its physical routes. Uniqueness identifies the selectors
with the original smooth coordinates, proving their smoothness and zero values.

5. Take the divided-field half-orbits through the two smooth section hits, anchored
at time zero. The invariant branches and finite transport give their half-line
existence, domain membership and endpoint limits. At parameter zero, ODE uniqueness
identifies them with `D.gamma`. On every finite segment, G09D applied to the smooth
initial section points proves local joint smoothness in parameter and time.
Uniqueness glues these local descriptions, including a short extension across zero.
Total functions may be extended arbitrarily off the resulting open solution domains.

6. Along either half-orbit the exact normal equation is
`partial_t F(eta_q) = K(eta_q) F(eta_q) + sum_b q_b dF(Y_b)(eta_q)/h(eta_q)`.
Differentiate at zero in direction `v` on finite time neighborhoods. Joint
smoothness permits commuting the derivatives. The reference identity
`F(gamma(t)) = 0` cancels the derivative-of-`K` term, and differentiation of the
finite parameter sum gives exactly `forcing v t`. This proves both scalar ODEs;
local joint smoothness also gives continuity of the variations up to time zero.
No derivative is passed through an improper integral.

7. At each endpoint use a constant eigenvector frame for the fixed divided-field
linearization. G09A2 gives jointly smooth invariant graphs with graph value and
first radial derivative zero at the origin for every parameter. The reference
tail covers the selected small graph ray, so `F` vanishes on that baseline ray.
G06A_FixedJetBranchBound bounds the fixed-radial-coordinate normal parameter
variation by a constant times `norm(v) * r^2`. The additional tangential term from
the anchored orbit's parameter-dependent radial coordinate is zero, because the
baseline function `F` is identically zero on that ray. Thus the same bound applies
to `zU` and `zS`, without bounding the tangential parameter derivative.

8. A regular endpoint parametrization has nonzero derivative. Choose a component
with nonzero derivative and shrink the coordinate interval; the one-dimensional
mean value estimate gives a lower bound for distance divided by absolute radial
coordinate, and bounded first derivative gives the upper bound. Hence distance
in the plane's sup norm is comparable to absolute radial coordinate. This changes
only constants in the quadratic estimates and gives the two stated Big-O bounds.

9. At the central point the nonzero functional `dF` annihilates the nonzero
reference velocity by the cofactor identity. Its kernel is exactly that tangent
line in the two-dimensional plane. The transverse section tangent is outside the
kernel, so `d != 0`. Differentiating the two anchor identities gives
`zU(v,0) = d * D_q sU(0)[v]` and `zS(v,0) = d * D_q sS(0)[v]`.
Subtracting proves the signed gap identity. Smoothness and vanishing of the two
coordinates imply the corresponding claims for their difference.

10. For another compatible choice `C'`, the reference-hit certificates and the
zero fallback imply both selectors are zero at parameter zero. Their continuity
puts nearby hits inside the intersection of the two section intervals. Intersect
the parameter neighborhoods and the eventual actual-hit sets. The labeled-branch
and no-other-hit uniqueness argument from step 3 then identifies the coordinates
pointwise there, even when the corridors and travel windows differ. Subtract to
obtain equality of gap germs. All neighborhoods concern the fixed finite `T`;
no uniformity as `T` tends to infinity is used.
-/
theorem separatrixFirstVariation {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T) :
    ∃ (C : GapChoices D T) (etaU etaS : (I → ℝ) → ℝ → Plane),
      let zU : (I → ℝ) → ℝ → ℝ := fun v t ↦
        fderiv ℝ (fun q ↦ D.F (etaU q t)) 0 v
      let zS : (I → ℝ) → ℝ → ℝ := fun v t ↦
        fderiv ℝ (fun q ↦ D.F (etaS q t)) 0 v
      let forcing : (I → ℝ) → ℝ → ℝ := fun v t ↦
        fderiv ℝ D.F (D.gamma t) (∑ b, v b • D.Y b (D.gamma t)) /
          D.timeFactor T (D.gamma t)
      let d : ℝ := deriv (fun s ↦ D.F (D.crossSection.parametrization s)) 0
      (∀ q ∈ C.parameters, ∀ s : ℝ,
        SeparatrixGap.IsUnstableHit C.outgoing q s ↔ s = C.unstableCoordinate q) ∧
      (∀ q ∈ C.parameters, ∀ s : ℝ,
        SeparatrixGap.IsStableHit C.incoming q s ↔ s = C.stableCoordinate q) ∧
      ContDiffOn ℝ ∞ C.unstableCoordinate C.parameters ∧
      ContDiffOn ℝ ∞ C.stableCoordinate C.parameters ∧
      ContDiffOn ℝ ∞ C.gap C.parameters ∧
      C.unstableCoordinate 0 = 0 ∧ C.stableCoordinate 0 = 0 ∧ C.gap 0 = 0 ∧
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
        ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ etaS p.1 p.2) (q, t)) ∧
      d ≠ 0 ∧
      (∀ v : I → ℝ,
        ContinuousOn (zU v) (Iic 0) ∧ ContinuousOn (zS v) (Ici 0) ∧
        (∀ t ≤ 0, HasDerivWithinAt (zU v)
          (D.cofactorAlong t * zU v t + forcing v t) (Iic 0) t) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (zS v)
          (D.cofactorAlong t * zS v t + forcing v t) (Ici 0) t) ∧
        Asymptotics.IsBigO atBot (zU v) (fun t ↦ ‖D.gamma t - D.pointMinus‖ ^ 2) ∧
        Asymptotics.IsBigO atTop (zS v) (fun t ↦ ‖D.gamma t - D.pointPlus‖ ^ 2) ∧
        d * fderiv ℝ C.gap 0 v = zU v 0 - zS v 0) ∧
      (∀ C' : GapChoices D T,
        ContinuousAt C'.unstableCoordinate 0 → ContinuousAt C'.stableCoordinate 0 →
        (∀ᶠ q in 𝓝 (0 : I → ℝ),
          SeparatrixGap.IsUnstableHit C'.outgoing q (C'.unstableCoordinate q) ∧
          SeparatrixGap.IsStableHit C'.incoming q (C'.stableCoordinate q)) →
        C'.unstableCoordinate =ᶠ[𝓝 0] C.unstableCoordinate ∧
        C'.stableCoordinate =ᶠ[𝓝 0] C.stableCoordinate ∧ C'.gap =ᶠ[𝓝 0] C.gap) := by
  obtain ⟨C, etaU, etaS, B⟩ := separatrixBranchFamilies D T hT
  have hu0 : C.unstableCoordinate 0 = 0 :=
    ((B.unstable_unique 0 C.zero_mem 0).mp C.reference_unstable_hit).symm
  have hs0 : C.stableCoordinate 0 = 0 :=
    ((B.stable_unique 0 C.zero_mem 0).mp C.reference_stable_hit).symm
  have hg0 : C.gap 0 = 0 := by simp [GapChoices.gap, hu0, hs0]
  have hnhds : C.parameters ∈ 𝓝 (0 : I → ℝ) :=
    C.parameters_open.mem_nhds C.zero_mem
  have hu : DifferentiableAt ℝ C.unstableCoordinate 0 :=
    (B.unstable_smooth.contDiffAt hnhds).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ C.stableCoordinate 0 :=
    (B.stable_smooth.contDiffAt hnhds).differentiableAt (by simp)
  let φ : ℝ → ℝ := fun s ↦ D.F (D.crossSection.parametrization s)
  have hdom : D.crossSection.parametrization 0 ∈ D.domain := by
    rw [D.section_zero, ← B.unstable_reference 0 le_rfl]
    exact (B.unstable_orbit 0 C.zero_mem).2.2.1 0 le_rfl
  have hφ : DifferentiableAt ℝ φ 0 := by
    have hF : DifferentiableAt ℝ D.F (D.crossSection.parametrization 0) :=
      (D.F_smooth.contDiffAt (D.domain_open.mem_nhds hdom)).differentiableAt (by simp)
    have hS : DifferentiableAt ℝ D.crossSection.parametrization 0 :=
      (D.crossSection.parametrization_smooth.contDiffAt
        (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos D.crossSection.radius_pos,
          D.crossSection.radius_pos⟩)).differentiableAt (by simp)
    exact hF.comp 0 hS
  have hanchor (s : (I → ℝ) → ℝ) (eta : (I → ℝ) → ℝ → Plane)
      (hdiff : DifferentiableAt ℝ s 0) (hzero : s 0 = 0)
      (heq : ∀ q ∈ C.parameters,
        eta q 0 = C.crossSection.parametrization (s q)) :
      ∀ v, fderiv ℝ (fun q ↦ D.F (eta q 0)) 0 v =
        deriv φ 0 * fderiv ℝ s 0 v := by
    have hevent : (fun q ↦ D.F (eta q 0)) =ᶠ[𝓝 0] (φ ∘ s) := by
      filter_upwards [hnhds] with q hq
      simp only [heq q hq, C.section_parametrization, Function.comp_apply, φ]
    rw [hevent.fderiv_eq]
    have hchain := hφ.hasDerivAt.comp_hasFDerivAt_of_eq 0 hdiff.hasFDerivAt hzero.symm
    rw [hchain.fderiv]
    intro v
    rfl
  have hanchorU := hanchor C.unstableCoordinate etaU hu hu0
    (fun q hq ↦ (B.unstable_orbit q hq).2.1)
  have hanchorS := hanchor C.stableCoordinate etaS hs hs0
    (fun q hq ↦ (B.stable_orbit q hq).2.1)
  refine ⟨C, etaU, etaS, B.unstable_unique, B.stable_unique,
    B.unstable_smooth, B.stable_smooth, B.unstable_smooth.sub B.stable_smooth,
    hu0, hs0, hg0, B.unstable_orbit, B.stable_orbit,
    B.unstable_reference, B.stable_reference, B.unstable_joint, B.stable_joint,
    sectionNormalDerivative_ne_zero D, ?_, B.compatible⟩
  intro v
  obtain ⟨hcu, hcs, hdu, hds⟩ := separatrixNormalEquation D T C etaU etaS B v
  obtain ⟨hbu, hbs⟩ := separatrixEndpointVariation D T C etaU etaS B v
  refine ⟨hcu, hcs, hdu, hds, hbu, hbs, ?_⟩
  change deriv φ 0 * fderiv ℝ C.gap 0 v =
    fderiv ℝ (fun q ↦ D.F (etaU q 0)) 0 v - fderiv ℝ (fun q ↦ D.F (etaS q 0)) 0 v
  rw [hanchorU v, hanchorS v]
  change deriv φ 0 * fderiv ℝ (fun q ↦ C.unstableCoordinate q - C.stableCoordinate q)
    0 v = _
  rw [fderiv_fun_sub hu hs]
  simp only [sub_apply, mul_sub]

end Hilbert16.Melnikov
