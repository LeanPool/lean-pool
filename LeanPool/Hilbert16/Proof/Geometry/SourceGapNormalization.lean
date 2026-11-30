/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.SourceGapMoments
public import LeanPool.Hilbert16.Analysis.Asymptotics.ConcentrationNormalization

/-!
# Quantitative normalization of the actual source gap Jacobian

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–251;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG node: `G08_SourceGapNormalization`.

This is the remaining geometric and analytic bridge in G08. The row-normalized matrix
is independent of auxiliary branch witnesses. Its error is measured against the identity,
including the diagonal sampler error. Neither dominance nor invertibility is an input.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open HostSourceFamily HostSectionGaps Filter

/-- The actual splitting derivative is a nonzero row scaling of a matrix whose entries
have errors bounded by constants times `log T / sqrt T` from the identity.

Source: §2.3, proof of `lem:melnikov`, lines 239–251; `G08_SourceGapNormalization`.
The sections are fixed before the constants, and the estimate is simultaneous for all
source-compatible witnesses using their parametrizations and coordinates. No existence
of such witnesses is assumed. No first-variation formula is assumed about their gap.

Proof (remaining stage-3 obligation):

1. If there is no matching `HostSectionGaps.Data d T` for any `T ≥ 1`, choose the
   identity matrix and constants zero. All data-dependent conclusions are vacuous.
   Otherwise choose one such witness. Its section origin lies in the corresponding
   open edge. Its transversality at parameter zero implies transversality for `X0`:
   the unperturbed field is multiplied by `1+TZ > 0`. Thus the hypotheses on the
   fixed charts in G06_MelnikovVariation hold independently of T. This preliminary
   case split addresses the arbitrary, possibly unsuitable sections in the statement.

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

5. Define N(T,e,b)=A(T,e,b)/L_e(T), using total real division for all T. Eventually
   T≥2 and every L_e is positive. Divide the preceding remainder bound by the lower
   mass bound and use (sqrt T)^2=T. This gives
   |N(T,e,b)−δ(e,b)|≤(K_eb/c_e) log T/sqrt T. Take K(e,b)=K_eb/c_e within a component
   and zero between components. A finite maximum of all mass and remainder thresholds
   makes these bounds simultaneous. Put r_e=a_e L_e(T) to obtain the displayed row
   scaling, with r_e≠0. Its estimate and threshold depend only on fixed source data
   and charts; the germ-identification neighborhood may depend on D. This proves
   exactly the stated quantifier order, without a uniform neighborhood over all D.
-/
theorem source_gap_normalization {s : ℕ} (d : HostSourceFamily.Data s)
    (sections : Edge s → SeparatrixGap.SignedSection) :
    ∃ (N : ℝ → Matrix (Edge s) (Edge s) ℝ) (K : Matrix (Edge s) (Edge s) ℝ),
      ∀ᶠ T : ℝ in atTop,
        (∀ e b, |N T e b - (if e = b then 1 else 0)| ≤
          K e b * Real.log T / Real.sqrt T) ∧
        ∀ D : HostSectionGaps.Data d T,
          (∀ e : Edge s,
            (D.localData e).crossSection.parametrization = (sections e).parametrization ∧
            (D.localData e).crossSection.coordinate = (sections e).coordinate) →
          HasFDerivAt (fun q : Edge s → ℝ ↦ gap D (q, 0)) (qDerivative D) 0 ∧
          ∃ r : Edge s → ℝ, (∀ e, r e ≠ 0) ∧
            ∀ e b, jacobian D e b = r e * N T e b := by
  classical
  by_cases hvalid : ∃ T : ℝ, 1 ≤ T ∧ ∃ D : HostSectionGaps.Data d T,
      ∀ e : Edge s,
        (D.localData e).crossSection.parametrization = (sections e).parametrization ∧
        (D.localData e).crossSection.coordinate = (sections e).coordinate
  · obtain ⟨L, A, c, C, a, hca, h⟩ := source_gap_moments d sections hvalid
    refine ⟨fun T e b ↦ A T e b / L T e, fun e b ↦ C e b / c e, ?_⟩
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with T hT hlarge
    have hpositive : 0 < T := lt_of_lt_of_le zero_lt_one hlarge
    have hnorm (e b : Edge s) := concentration_normalization_bound
      (hca e).1 hpositive (hT.1 e) (hT.2.1 e b)
    refine ⟨fun e b ↦ (hnorm e b).2, ?_⟩
    intro D hD
    obtain ⟨hdiff, hJac⟩ := hT.2.2 D hD
    refine ⟨hdiff, fun e ↦ a e * L T e,
      fun e ↦ mul_ne_zero (hca e).2 (hnorm e e).1.ne', ?_⟩
    intro e b
    rw [hJac e b]
    field_simp [(hnorm e e).1.ne']
  · refine ⟨fun _ e b ↦ if e = b then 1 else 0, fun _ _ ↦ 0, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    refine ⟨?_, ?_⟩
    · intro e b
      simp
    · intro D hD
      exact (hvalid ⟨T, hT, D, hD⟩).elim

end Hilbert16
