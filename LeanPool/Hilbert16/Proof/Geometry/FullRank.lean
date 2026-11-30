/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.EdgeSamples
public import LeanPool.Hilbert16.Proof.Geometry.Perturbations
public import LeanPool.Hilbert16.Proof.Analysis.Concentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanPool.Hilbert16.Proof.Geometry.SourceGapNormalization
public import LeanPool.Hilbert16.Analysis.Asymptotics.LogSqrtError
public import LeanPool.Hilbert16.Algebra.Matrix.EventualRowDominance

/-!
# Full rank of the source separatrix splitting

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3,
Lemma `lem:melnikov`, lines 217–251; `coord/PROOF_ROUTE.md`, Section 2, item 3.
DAG node: `G08_FullRank`.

The field, samplers, signed ODE gaps and Jacobian are the existing source definitions.
The nominal positive ratios and signed sections are fixed before choosing the threshold.
Local section intervals may be shortened while retaining their parametrizations and
coordinates. The theorem applies to every supplied source-compatible branch witness on
those sections. Constructing such witnesses is a separate geometric/ODE obligation;
neither their existence nor a Melnikov formula is made an extra analytic hypothesis here.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open HostSourceFamily HostSectionGaps

/-- For the explicit source host with any positive nominal saddle ratios, the actual
gap Jacobian is strictly diagonally dominant, has nonzero determinant and is a matrix
unit for every sufficiently large finite `T`.

Source: §2.3, Lemma `lem:melnikov`, lines 239–251, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; DAG node `G08_FullRank`.
The field is `HostSourceFamily.polynomialField d T q 0`, and both matrix indices are
the same `4*s^2+2` source edges. `d` already requires `s≥2` and positive ratios.
`D` certifies actual stable/unstable ODE hits on an open neighborhood of `(q,τ)=0`.
The matching equalities fix the signed charts but allow smaller section radii and
parameter neighborhoods. No smoothness of the hit functions, integral formula,
concentration estimate or matrix condition is assumed. `HasFDerivAt` explicitly
certifies the interpretation of the total `qDerivative` as the actual first variation.
No regularity in the varying ratio parameter is concluded here.

Proof (to be formalized in stage 3):

1. Use G04_EdgeSamples and G05_Perturbations to identify the explicit source samplers
   with the full edge indicators. The A, B and C blocks have respectively `2*s^2`,
   `2*s^2+1` and one edge. Every edge has one or two interior samples. On every sample
   of row e the sampler for column b in the same component equals the Kronecker delta
   δ(e,b). This includes both samples of a two-sample B edge. Z is nonnegative, has
   precisely these quadratic zeros on each closed edge, and is positive at the ends.
   Perturbations from other components vanish identically along the edge, because
   they contain the square of its active factor.

2. Apply G06_MelnikovVariation to the actual source field at fixed τ=0. Its smooth
   local branch hits agree near zero with those supplied by D: the endpoint and
   positive ray identify the same saddle half-branch by local uniqueness, ODE
   uniqueness identifies its continuation, and transversality and the no-earlier-hit
   clauses identify its section crossing. Restrict to the common open parameter
   neighborhood. Thus the genuine gap is differentiable in q, with the Melnikov
   partial derivatives. Componentwise differentiability gives the displayed
   HasFDerivAt for the vector. Both nominal coordinates are zero by LocalData,
   hence the nominal vector gap is zero.

   In the X₀ time coordinate, G06 supplies a finite positive measure μ_e independent
   of T, with a smooth positive density near each sample and integrable endpoint
   behavior for every positive saddle ratio. For the fixed section there is a
   nonzero coordinate factor a_e (allowing either sign), common to every column in
   row e. The actual Jacobian is J(e,b)=a_e*A(e,b), where A(e,b) is the integral of
   P_b/(1+TZ) against μ_e in the same component and is zero in other components.
   Normalizing the integrating factor at a different point only rescales the whole
   measure and its compensating row factor. This formula concerns the existing gap,
   not a gap defined by an integral. It also explains why shortening the section
   or changing its auxiliary branch witnesses does not change the derivative germ.

3. Transport μ_e to a regular compact edge coordinate, verifying the local density
   and quadratic-zero hypotheses with G04 and G06. G07_Concentration yields
   positive c_e,C_e with c_e/sqrt(T) ≤ L_e(T) ≤ C_e/sqrt(T) eventually, where
   L_e(T)=∫(1+TZ)⁻¹ dμ_e. In particular L_e(T)>0. At a two-sample edge the two
   positive contributions add; they need not have equal weights. The finite measure
   and bounded polynomial multipliers also give all needed integrability statements.

4. For a same-component pair set Q(e,b)=P_b−δ(e,b). It vanishes at every sample of
   row e. G07 gives R(e,b)=∫Q(e,b)/(1+TZ) dμ_e = O(log(T)/T).
   Integral linearity gives A(e,b)=δ(e,b)*L_e+R(e,b). For other components set
   R(e,b)=0. In particular the diagonal is L_e plus the integral of (P_e−1)/(1+TZ),
   rather than just L_e. On the C edge P_C=1, so this diagonal error is zero.

5. Divide row e by its positive L_e, obtaining N(e,b)=A(e,b)/L_e. The error
   |N(e,b)−δ(e,b)| is bounded by a constant times log(T)/sqrt(T) for T>1.
   G08_LogOverPositivePower, at exponent 1/2, makes this tend to zero. The estimate
   uses neither positivity of P_b away from its samples nor a bound on the row factor.

6. Set n=4*s^2+2 and ε=1/(2*(n+1)). Finitely many entries have a common finite
   positive threshold T₀ beyond which all errors are less than ε. Increase T₀ to
   include all mass and remainder thresholds. For every T≥T₀ the diagonal absolute
   value exceeds 1−ε, whereas each row's off-diagonal sum is at most (n−1)*ε<1−ε.
   The constants depend only on the fixed ratios, source data and signed sections,
   not on D's auxiliary witnesses or neighborhood. Thus one T₀ serves every D
   matching those charts.

7. Multiply this inequality by |a_e|*L_e>0, using J(e,b)=a_e*L_e*N(e,b).
   Absolute values and finite sums factor, giving strict row diagonal dominance of
   the actual Jacobian. A reversal or regular rescaling of the signed section chart
   multiplies the entire row by the same nonzero scalar and preserves this inequality.

8. G08_StrictDiagonalDet (`det_ne_zero_of_sum_row_lt_diag`) gives nonzero determinant
   over ℝ. G08_MatrixUnitDet (`Matrix.isUnit_iff_isUnit_det` and scalar
   `isUnit_iff_ne_zero`) gives a two-sided matrix inverse. Since the entries are the
   images of the coordinate basis under the certified q derivative, this is precisely
   invertibility of the first derivative in the S splitting parameters. Choose any
   finite T≥T₀ for the subsequent host construction.
-/
theorem fullRank {s : ℕ} (d : HostSourceFamily.Data s)
    (sections : Edge s → SeparatrixGap.SignedSection) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ D : HostSectionGaps.Data d T,
      (∀ e : Edge s,
        (D.localData e).crossSection.parametrization = (sections e).parametrization ∧
        (D.localData e).crossSection.coordinate = (sections e).coordinate) →
      gap D 0 = 0 ∧
      HasFDerivAt (fun q : Edge s → ℝ ↦ gap D (q, 0)) (qDerivative D) 0 ∧
      (∀ e : Edge s,
        ∑ b ∈ Finset.univ.erase e, |jacobian D e b| < |jacobian D e e|) ∧
      (jacobian D).det ≠ 0 ∧ IsUnit (jacobian D) := by
  obtain ⟨N, K, hsource⟩ := source_gap_normalization d sections
  have hN : ∀ e b, Filter.Tendsto (fun T ↦ N T e b) Filter.atTop
      (nhds (if e = b then 1 else 0)) := by
    intro e b
    exact tendsto_of_log_sqrt_error (hsource.mono fun T hT ↦ hT.1 e b)
  have hmatrix := eventually_row_scaled_diagonal_dominant N hN
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hsource.and hmatrix)
  refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro T hT D hsections
  obtain ⟨hdata, hdom⟩ := hT₀ T (le_trans (le_max_left _ _) hT)
  obtain ⟨hderiv, r, hr, hJ⟩ := hdata.2 D hsections
  have hzero : gap D 0 = 0 := by
    funext e
    change (D.localData e).unstableCoordinate 0 - (D.localData e).stableCoordinate 0 = 0
    rw [(D.localData e).unstable_zero, (D.localData e).stable_zero, sub_self]
  refine ⟨hzero, hderiv, ?_⟩
  have hJeq : jacobian D = (fun e b ↦ r e * N T e b : Matrix (Edge s) (Edge s) ℝ) := by
    funext e b
    exact hJ e b
  rw [hJeq]
  exact hdom r hr

end Hilbert16
