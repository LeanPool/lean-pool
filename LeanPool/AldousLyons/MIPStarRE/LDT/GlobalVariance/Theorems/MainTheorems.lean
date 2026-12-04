/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.GlobalVariance.Theorems.TransportChain.SumForm

/-! # Main variance theorem reductions

This module contains the high-level theorem reductions for
`lem:local-variance-of-points`, `lem:global-variance-of-points`, and
`lem:generalize-b`. These combine the algebraic identities, collision
expansions, and transport estimates from the preceding modules into the final
statement records used by downstream consumers.
-/

namespace MIPStarRE.LDT.GlobalVariance

open MIPStarRE.LDT
open MIPStarRE.LDT.Preliminaries
open MIPStarRE.LDT.MakingMeasurementsProjective
open MIPStarRE.LDT.ExpansionHypercubeGraph
open scoped BigOperators MatrixOrder Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Strategy-state reductions -/

@[expose] public section

/-- Strict reduction for `lem:local-variance-of-points` on the strategy state.

Compared with the former supplied-bounds reduction, this theorem does not require
the local-variance bound as a separate hypothesis: it derives it from
the edgewise weighted squared-norm estimate using
`localVarianceDeviationAtPolynomial_eq_two_pointConditionedLocalVarianceAtPolynomial`.
The remaining analytic input is exactly the paper's six-step edge transport
bound, not a conclusion-shaped local-variance hypothesis. -/
lemma localVarianceOfPointsFromEdgeDeviation
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta : Error)
    (G : SubMeas (Polynomial params) ι)
    (hedge :
      ∀ g : Polynomial params,
        localVarianceDeviationAtPolynomial params strategy strategy.state G g ≤
          localVarianceOfPointsError params eps delta) :
    LocalVarianceOfPointsStatement params strategy strategy.state G eps delta := by
  refine
    { aggregateEdgeComparison := by
        exact sddRel_unit_family_of_pointwise strategy.state
          (rerandomizeCoord params)
          (localVarianceLeftFamily params strategy G)
          (localVarianceRightFamily params strategy G)
          (fun uv g =>
            weightedPointConditionedOperatorAtPolynomial params strategy G g uv.1)
          (fun uv g =>
            weightedPointConditionedOperatorAtPolynomial params strategy G g uv.2)
          (by
            intro uv
            simp [localVarianceLeftFamily])
          (by
            intro uv
            simp [localVarianceRightFamily])
          (localVarianceOfPointsError params eps delta) (by
            intro g
            simpa [localVarianceDeviationAtPolynomial] using hedge g)
      pointwiseEdgeNormBound := hedge
      pointwiseLocalVarianceBound :=
        fun g => pointConditionedLocalVarianceAtPolynomial_le_of_deviation
          params strategy G (hedge g)
      averagedLocalVarianceBound :=
        avgOver_polynomialDistribution_le_of_pointwise params
          (fun g => pointConditionedLocalVarianceAtPolynomial params strategy G g)
          (localVarianceOfPointsError params eps delta)
          (fun g => pointConditionedLocalVarianceAtPolynomial_le_of_deviation
            params strategy G (hedge g)) }

-- This lemma builds the global-variance record from the local record and the
-- expansion transfer, expanding several indexed operator families.
/-- Reduction for `lem:global-variance-of-points` on the strategy state.

This theorem proves the independent-points norm bound from the local edge norm
estimate by applying `lem:local-to-global` to the weighted state and using the
exact norm/variance identities above. The remaining analytic input is the local
edge transport estimate from `lem:local-variance-of-points`. -/
lemma globalVarianceOfPointsFromLocalDeviation
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta : Error)
    (G : SubMeas (Polynomial params) ι)
    (hlocalDev :
      ∀ g : Polynomial params,
        localVarianceDeviationAtPolynomial params strategy strategy.state G g ≤
          localVarianceOfPointsError params eps delta) :
    GlobalVarianceOfPointsStatement params strategy strategy.state G eps delta := by
  let hlocal := localVarianceOfPointsFromEdgeDeviation params strategy eps delta G hlocalDev
  have hglobalNorm :
      ∀ g : Polynomial params,
        globalVarianceDeviationAtPolynomial params strategy strategy.state G g ≤
          globalVarianceOfPointsError params eps delta :=
    globalVarianceOfPoints_bound_of_local params eps delta
      (fun g => globalVarianceDeviationAtPolynomial params strategy strategy.state G g)
      (fun g => localVarianceDeviationAtPolynomial params strategy strategy.state G g)
      (globalVarianceDeviationAtPolynomial_le_m_localVarianceDeviationAtPolynomial
        params strategy G)
      hlocalDev
  have hglobalVariance :
      ∀ g : Polynomial params,
        pointConditionedGlobalVarianceAtPolynomial params strategy G g ≤
          globalVarianceOfPointsError params eps delta :=
    globalVarianceOfPoints_bound_of_local params eps delta
      (fun g => pointConditionedGlobalVarianceAtPolynomial params strategy G g)
      (fun g => pointConditionedLocalVarianceAtPolynomial params strategy G g)
      (pointConditionedExpansionTransfer params strategy G)
      hlocal.pointwiseLocalVarianceBound
  refine
    { aggregateGlobalComparison := by
        exact sddRel_unit_family_of_pointwise strategy.state
          (independentPointPair params)
          (globalVarianceLeftFamily params strategy G)
          (globalVarianceRightFamily params strategy G)
          (fun uv g =>
            weightedPointConditionedOperatorAtPolynomial params strategy G g uv.1)
          (fun uv g =>
            weightedPointConditionedOperatorAtPolynomial params strategy G g uv.2)
          (by
            intro uv
            simp [globalVarianceLeftFamily, localVarianceLeftFamily])
          (by
            intro uv
            simp [globalVarianceRightFamily, localVarianceRightFamily])
          (globalVarianceOfPointsError params eps delta) (by
            intro g
            simpa [globalVarianceDeviationAtPolynomial] using hglobalNorm g)
      pointwiseGlobalNormBound := hglobalNorm
      pointwiseExpansionTransfer := pointConditionedExpansionTransfer params strategy G
      pointwiseGlobalVarianceBound := hglobalVariance
      averagedGlobalVarianceBound :=
        avgOver_polynomialDistribution_le_of_pointwise params
          (fun g => pointConditionedGlobalVarianceAtPolynomial params strategy G g)
          (globalVarianceOfPointsError params eps delta) hglobalVariance }

-- The sum-level transfer expands both the global and local deviation families
-- over all polynomials.
/-- Sum-level local-to-global transfer for the polynomial-indexed squared-norm
form of `lem:global-variance-of-points`.

This is the unnormalized analogue of the pointwise
`globalVarianceDeviationAtPolynomial_le_m_localVarianceDeviationAtPolynomial`:
the independent-points deviation summed over all polynomials is at most `m`
times the corresponding edge-deviation sum. -/
lemma globalVarianceDeviation_sum_le_m_mul_localVarianceDeviation_sum
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (G : SubMeas (Polynomial params) ι) :
    (∑ g : Polynomial params,
      globalVarianceDeviationAtPolynomial params strategy strategy.state G g) ≤
      (params.m : Error) *
        ∑ g : Polynomial params,
          localVarianceDeviationAtPolynomial params strategy strategy.state G g := by
  calc
    (∑ g : Polynomial params,
      globalVarianceDeviationAtPolynomial params strategy strategy.state G g)
        ≤ ∑ g : Polynomial params,
            (params.m : Error) *
              localVarianceDeviationAtPolynomial params strategy strategy.state G g :=
          Finset.sum_le_sum fun g _ =>
            globalVarianceDeviationAtPolynomial_le_m_localVarianceDeviationAtPolynomial
              params strategy G g
    _ = (params.m : Error) *
        ∑ g : Polynomial params,
          localVarianceDeviationAtPolynomial params strategy strategy.state G g := by
          rw [Finset.mul_sum]

-- This polynomial-sum lemma combines the previous transfer with the public
-- error normalization, and its expanded statement has a large checked form.
/-- A polynomial-sum local-variance bound implies the corresponding sum-form
global-variance bound with the paper's `24m(ε + δ + md/q)` error term.

The hypothesis `hlocal` is the paper's `eq:equivalent-local-variance`
(`references/ldt-paper/expansion.tex:317--321`). The conclusion is the
sum-form squared-norm bound underlying `eq:global-variance-of-points-equation`
(`references/ldt-paper/expansion.tex:325--353`). -/
lemma globalVarianceDeviation_sum_le_of_localVarianceDeviation_sum_le
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta : Error)
    (G : SubMeas (Polynomial params) ι)
    (hlocal :
      (∑ g : Polynomial params,
        localVarianceDeviationAtPolynomial params strategy strategy.state G g) ≤
        localVarianceOfPointsError params eps delta) :
    (∑ g : Polynomial params,
      globalVarianceDeviationAtPolynomial params strategy strategy.state G g) ≤
      globalVarianceOfPointsError params eps delta := by
  calc
    (∑ g : Polynomial params,
      globalVarianceDeviationAtPolynomial params strategy strategy.state G g)
        ≤ (params.m : Error) *
            ∑ g : Polynomial params,
              localVarianceDeviationAtPolynomial params strategy strategy.state G g :=
          globalVarianceDeviation_sum_le_m_mul_localVarianceDeviation_sum
            params strategy G
    _ ≤ (params.m : Error) * localVarianceOfPointsError params eps delta :=
          mul_le_mul_of_nonneg_left hlocal (by positivity)
    _ = globalVarianceOfPointsError params eps delta := by
          simp only [globalVarianceOfPointsError, localVarianceOfPointsError]
          ring

-- This theorem applies the post-triangle transport-chain bound to the
-- strategy-state local-variance record.
/-- Strategy-state reduction for `lem:local-variance-of-points` from the
post-triangle six-step transport-chain bound.

This replaces the final displayed edge estimate by the bound produced after
applying `prop:triangle-inequality-for-approx_delta` with `k = 6` to the six
paper steps (`2δ + 2ε + md/q + md/q + 2ε + 2δ`). Thus the named estimate is
`∀ g, localVarianceDeviationAtPolynomial … g ≤ localVarianceTransportChainError …`.
The absorption into the public `24(ε + δ + md/q)` statement is proved above. -/
lemma localVarianceOfPointsFromTransportChainBound
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (G : SubMeas (Polynomial params) ι)
    (hchain :
      ∀ g : Polynomial params,
        localVarianceDeviationAtPolynomial params strategy strategy.state G g ≤
          localVarianceTransportChainError params eps delta) :
    LocalVarianceOfPointsStatement params strategy strategy.state G eps delta := by
  refine localVarianceOfPointsFromEdgeDeviation params strategy eps delta G ?_
  intro g
  exact le_trans (hchain g)
    (localVarianceTransportChainError_le_localVarianceOfPointsError
      params strategy hgood)

-- This theorem composes the transport-chain bound with the global-variance
-- reduction and therefore checks both record structures.
/-- Strategy-state global-variance reduction from the post-triangle six-step
local-variance transport-chain bound. -/
lemma globalVarianceOfPointsFromTransportChainBound
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (G : SubMeas (Polynomial params) ι)
    (hchain :
      ∀ g : Polynomial params,
        localVarianceDeviationAtPolynomial params strategy strategy.state G g ≤
          localVarianceTransportChainError params eps delta) :
    GlobalVarianceOfPointsStatement params strategy strategy.state G eps delta := by
  refine globalVarianceOfPointsFromLocalDeviation params strategy eps delta G ?_
  intro g
  exact le_trans (hchain g)
    (localVarianceTransportChainError_le_localVarianceOfPointsError
      params strategy hgood)

-- The paper-facing theorem invokes the transport-chain theorem and the
-- strategy-state global-variance record constructor.
/-- Paper origin: `references/ldt-paper/expansion.tex:325-353`
(`\label{lem:global-variance-of-points}`).

Statement of the global variance lemma for the point measurements.  The paper
assumes a good projective strategy and a polynomial
submeasurement `G`, and proves the independent-points comparison with error
`24m(ε + δ + md/q)`.  In particular, the local and global variance estimates
are conclusions to be proved, not additional hypotheses of the theorem. -/
lemma globalVarianceOfPoints
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (G : SubMeas (Polynomial params) ι) :
    GlobalVarianceOfPointsStatement params strategy strategy.state G eps delta := by
  refine
    globalVarianceOfPointsFromTransportChainBound
      params strategy eps delta gamma hgood G ?_
  intro g
  exact localVarianceTransportChainBound params strategy eps delta gamma hgood G g

end

end MIPStarRE.LDT.GlobalVariance
