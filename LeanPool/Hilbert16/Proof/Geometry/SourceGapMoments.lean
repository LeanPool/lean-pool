/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.SourceGapIntegralModel

/-!
# Unnormalized moment estimates for the actual source gap

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 239–251;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG: `G08_SourceGapMoments`.

This isolates the geometric, ODE and integration obligations preceding division by the
row mass. `A` is the unnormalized block Melnikov matrix and `L` is its positive mass.
The witness at one finite `T ≥ 1` certifies that the fixed sections are suitable;
it is not an extra hypothesis of `source_gap_normalization`.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open HostSourceFamily HostSectionGaps Filter

/-- Source gap moment bounds before row normalization.

Source: §2.3, lines 239–251; `G08_SourceGapMoments`.
The mass `L`, moments `A`, constants `c,C` and signed row factors `a` are fixed before
quantifying over the supplied branch witnesses. In particular, no gap differentiability
or integral identity is assumed. The entries `A(T,e,b)` are the same-component sampler
integrals and zero between different components; `L(T,e)` is the mass integral with
sampler one. The diagonal remainder is `P_e - 1`, not identically zero.

Proof (remaining stage-3 obligation):

1. Choose the supplied witness at `T₁ ≥ 1`. Its origins are in the open source edges.
   At `(q,τ)=0`, the field is `(1+T₁ Z)X0`. Since `Z ≥ 0`, transversality of this
   witness implies transversality to `X0`. Matching the parametrizations transfers
   the section derivatives. Thus the hypotheses of G06 hold for the fixed sections,
   independently of the later value of `T`. No common section radius is needed.

2. G04_EdgeSamples and G05_Perturbations identify the explicit HostSourceFamily
   samplers with the full edge indicators. Each row has one or two interior samples;
   every same-component sampler has value δ(e,b) at every sample of row e. The
   concentration polynomial Z is nonnegative and has precisely nondegenerate
   quadratic zeros at these samples, and is positive at the endpoints. A perturbation
   from a different component contains the square of the row's active factor and
   has identically zero normal forcing on that edge.

3. Apply G06_MelnikovVariation with the fixed sections. It constructs finite positive
   measures μ_e, independent of T, with positive smooth density in a regular open-edge
   coordinate and integrable endpoint powers for every positive saddle ratio. It also
   gives nonzero signed coordinate factors a_e and smooth local branch-hit selectors.
   For any matching supplied D and fixed T≥0, the labeled endpoint and positive ray
   select the same saddle half-branch by the local stable/unstable manifold theorem.
   ODE uniqueness identifies its continuation; the no-earlier-hit condition and
   transversality identify its section crossing. If the two section radii differ,
   both contain an interval around zero; the local crossing persists in that interval,
   and uniqueness of the labeled half-branch and first crossing gives equality there.
   Intersect the finitely many parameter neighborhoods and restrict to τ=0. The gap
   germs agree, so the supplied gap is differentiable in q and its fderiv is the
   Melnikov derivative. Total extensions outside the neighborhood are irrelevant.
   Consequently J_D(e,b)=a_e A(T,e,b), with A the same-component integral of
   P_b/(1+TZ) against μ_e, and zero in other components. All row factors are nonzero.

4. Pull μ_e back to the regular closed-edge coordinate from G04 (or use the regular
   curve of G06 and the change of regular coordinate). Its local densities are smooth
   and positive at every sample. G04's coordinate-independent quadratic-zero result
   supplies G07's local hypotheses. Finiteness controls the endpoints. G07_Concentration
   gives L_e(T)=∫(1+TZ)⁻¹ dμ_e ≥ c_e/sqrt T with c_e>0 eventually. The same theorem
   applied to Q=P_b−δ(e,b), which vanishes at every sample, gives
   |R(T,e,b)|≤K_eb log T/T. Integrability permits linearity, yielding
   A(T,e,b)=δ(e,b)L_e(T)+R(T,e,b). In different components both the Kronecker term
   and remainder are zero. In particular the diagonal error is the integral of P_e−1,
   not zero in general; both samples of a two-sample edge must be used.

5. For `T ≥ 0`, define `L(T,e)` to be the integral of `(1+TZ)⁻¹` against `μ_e`;
   define `A(T,e,b)` to be the sampler integral within the active component and zero
   otherwise. Extend these functions by the same total real integral formulas for
   other `T`; no estimate is claimed there. The previous step gives positive `c_e`
   and remainder constants `C_eb`, with separate finite thresholds. For each pair,
   linearity of integrable functions identifies `A(T,e,b)-δ(e,b)L(T,e)` with the
   remainder integral. In different components both terms are zero: `e=b` would
   imply equality of components. Take `C_eb=0` for these entries. Intersect the finitely
   many tails and the tail `T ≥ 1`. This proves both simultaneous estimates. The
   common signed factors from step 3 give `J_D(e,b)=a_e A(T,e,b)` for every matching
   `D`; only the neighborhood for germ equality may depend on `D`.
-/
theorem source_gap_moments {s : ℕ} (d : HostSourceFamily.Data s)
    (sections : Edge s → SeparatrixGap.SignedSection)
    (hvalid : ∃ T : ℝ, 1 ≤ T ∧ ∃ D : HostSectionGaps.Data d T,
      ∀ e : Edge s,
        (D.localData e).crossSection.parametrization = (sections e).parametrization ∧
        (D.localData e).crossSection.coordinate = (sections e).coordinate) :
    ∃ (L : ℝ → Edge s → ℝ) (A : ℝ → Matrix (Edge s) (Edge s) ℝ)
      (c : Edge s → ℝ) (C : Matrix (Edge s) (Edge s) ℝ) (a : Edge s → ℝ),
      (∀ e, 0 < c e ∧ a e ≠ 0) ∧
      ∀ᶠ T : ℝ in atTop,
        (∀ e, c e / Real.sqrt T ≤ L T e) ∧
        (∀ e b, |A T e b - (if e = b then 1 else 0) * L T e| ≤
          C e b * Real.log T / T) ∧
        ∀ D : HostSectionGaps.Data d T,
          (∀ e : Edge s,
            (D.localData e).crossSection.parametrization = (sections e).parametrization ∧
            (D.localData e).crossSection.coordinate = (sections e).coordinate) →
          HasFDerivAt (fun q : Edge s → ℝ ↦ gap D (q, 0)) (qDerivative D) 0 ∧
          ∀ e b, jacobian D e b = a e * A T e b := by
  obtain ⟨μ, a, hfinite, ha, hdensity, hJac⟩ :=
    source_gap_integral_model d sections hvalid
  obtain ⟨M, hmeasure, hcont, hsmooth, hvalue⟩ :=
    source_moment_geometry d μ hfinite hdensity
  obtain ⟨c, C, hc, hbounds⟩ :=
    concentration_moments (sourceMomentZ d) M (sourceMomentSampler d) hcont hsmooth hvalue
  refine ⟨(fun T e ↦ (M e).mass T), (fun T e b ↦ (M e).moment (sourceMomentSampler d e b) T),
    c, C, a, (fun e ↦ ⟨hc e, ha e⟩), ?_⟩
  filter_upwards [hbounds, eventually_ge_atTop (0 : ℝ)] with T hbounds hT
  refine ⟨hbounds.1, hbounds.2, ?_⟩
  intro H hH
  obtain ⟨hderiv, hentry⟩ := hJac T hT H hH
  refine ⟨hderiv, ?_⟩
  intro e b
  simpa only [QuadraticMomentData.moment, hmeasure e] using hentry e b

end Hilbert16
