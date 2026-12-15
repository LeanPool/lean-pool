/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.ComparisonLemmas.LdSandwichLineOnePoint.CauchySchwarz

/-!
# Section 12 pasting: line one-point transport — core theorems

Internal helper module; part of the file-split for `#1127`.

## References

- `references/ldt-paper/ld-pasting.tex`
- `blueprint/src/chapter/ch09_pasting.tex`
-/

@[expose] public section

namespace MIPStarRE.LDT.Pasting

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.CommutativityPoints
open scoped BigOperators MatrixOrder Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The post-deletion analytic transport in `lem:ld-sandwich-line-one-point`.

The substantive paper gap is now the averaged linear defect bound
`ldSandwichLineOnePoint_prefix_linearDefect_average_cauchySchwarz_bound`; this
lemma is only the proved reduction that reinstates the `max 0` bipartite
consistency error using the measurement-valued right family. -/
lemma ldSandwichLineOnePoint_prefix_cauchySchwarz_transport
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (family : IdxPolyFamily params ι)
    (gamma zeta : Error)
    {k i : ℕ} (hi : i < k) (hi0 : i ≠ 0)
    (facts : LdSandwichLineOnePointAdjointRawCoreBound params strategy family gamma zeta hi) :
    bipartiteConsError strategy.state
      (uniformDistribution (SandwichedLineQuestion params k))
      (ldSandwichLineOnePointPrefixOriginalFamily params family hi)
      (ldSandwichLineOnePointRightFamily params strategy family k i)
      ≤
    bipartiteConsError strategy.state
      (uniformDistribution (SandwichedLineQuestion params k))
      (ldSandwichLineOnePointPrefixMovedFamily params family hi)
      (ldSandwichLineOnePointRightFamily params strategy family k i) +
      2 * Real.sqrt (commuteGHalfSandwichError params gamma zeta (i + 1)) := by
  have hgap :=
    ldSandwichLineOnePoint_prefix_linearDefect_average_cauchySchwarz_bound
      params strategy family gamma zeta hi hi0 facts
  have hrightTotal :
      ∀ q : SandwichedLineQuestion params k,
        ((ldSandwichLineOnePointRightFamily params strategy family k i) q).total = 1 := by
    intro q
    exact ldSandwichLineOnePointRightFamily_total_eq_one params strategy family hi q
  exact
    bipartiteConsError_le_of_linearDefect_average_bound
      strategy.state
      (uniformDistribution (SandwichedLineQuestion params k))
      (ldSandwichLineOnePointPrefixOriginalFamily params family hi)
      (ldSandwichLineOnePointPrefixMovedFamily params family hi)
      (ldSandwichLineOnePointRightFamily params strategy family k i)
      (2 * Real.sqrt (commuteGHalfSandwichError params gamma zeta (i + 1)))
      hrightTotal
      hgap

/-- Scalar residual for the nonzero-coordinate branch of
`lem:ld-sandwich-line-one-point`.

This is the match-mass lower-bound step after unfolding `ConsRel`: it bounds the
averaged off-diagonal defect for the prefix-marginalized one-point family.  The
helper consumes only the adjoint raw-core bound; endpoint identifications,
raw-family reindexing, exact tail deletion, and match-mass expansion are now
proved directly in the local lemmas that use them. -/
lemma ldSandwichLineOnePoint_matchMass_lower_bound
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma zeta : Error)
    (heps_nonneg : 0 ≤ eps)
    (hdelta_nonneg : 0 ≤ delta)
    (hgamma_nonneg : 0 ≤ gamma)
    (hzeta_nonneg : 0 ≤ zeta)
    (hzeta_le : zeta ≤ 1)
    (family : IdxPolyFamily params ι)
    {k i : ℕ} (hi : i < k) (hi0 : i ≠ 0)
    (facts : LdSandwichLineOnePointAdjointRawCoreBound params strategy family gamma zeta hi)
    (hmovedEndpoint :
      ConsRel strategy.state
        (uniformDistribution (SandwichedLineQuestion params k))
        (ldSandwichLineOnePointPrefixMovedFamily params family hi)
        (ldSandwichLineOnePointRightFamily params strategy family k i)
        (zeta + Real.sqrt (8 * (params.m : Error) * min eps 1 + 4 * min delta 1))) :
    bipartiteConsError strategy.state
      (uniformDistribution (SandwichedLineQuestion params k))
      (ldSandwichLineOnePointPrefixOriginalFamily params family hi)
      (ldSandwichLineOnePointRightFamily params strategy family k i)
      ≤ ldSandwichLineOnePointError params eps delta gamma zeta k := by
  have htransport :=
    ldSandwichLineOnePoint_prefix_cauchySchwarz_transport
      params strategy family gamma zeta hi hi0 facts
  have hendpoint :
      bipartiteConsError strategy.state
        (uniformDistribution (SandwichedLineQuestion params k))
        (ldSandwichLineOnePointPrefixMovedFamily params family hi)
        (ldSandwichLineOnePointRightFamily params strategy family k i) ≤
        zeta + Real.sqrt (8 * (params.m : Error) * min eps 1 + 4 * min delta 1) :=
    hmovedEndpoint.offDiagonalBound
  have hprefix_le :
      bipartiteConsError strategy.state
        (uniformDistribution (SandwichedLineQuestion params k))
        (ldSandwichLineOnePointPrefixOriginalFamily params family hi)
        (ldSandwichLineOnePointRightFamily params strategy family k i) ≤
        zeta + Real.sqrt (8 * (params.m : Error) * min eps 1 + 4 * min delta 1) +
          2 * Real.sqrt (commuteGHalfSandwichError params gamma zeta (i + 1)) := by
    calc
      bipartiteConsError strategy.state
          (uniformDistribution (SandwichedLineQuestion params k))
          (ldSandwichLineOnePointPrefixOriginalFamily params family hi)
          (ldSandwichLineOnePointRightFamily params strategy family k i)
          ≤ bipartiteConsError strategy.state
              (uniformDistribution (SandwichedLineQuestion params k))
              (ldSandwichLineOnePointPrefixMovedFamily params family hi)
              (ldSandwichLineOnePointRightFamily params strategy family k i) +
              2 * Real.sqrt (commuteGHalfSandwichError params gamma zeta (i + 1)) := htransport
      _ ≤ zeta + Real.sqrt (8 * (params.m : Error) * min eps 1 + 4 * min delta 1) +
              2 * Real.sqrt (commuteGHalfSandwichError params gamma zeta (i + 1)) := by
            exact add_le_add hendpoint (le_refl _)
  exact le_trans hprefix_le <|
    ldSandwichLineOnePoint_endpoint_comm_error_le
      params eps delta gamma zeta (Nat.succ_pos i) (Nat.succ_le_of_lt hi)
      heps_nonneg hdelta_nonneg hgamma_nonneg hzeta_nonneg hzeta_le

/-- Turn the scalar match-mass lower bound into the `ConsRel` needed by the
public line-one-point statement. -/
lemma ldSandwichLineOnePoint_nonzero_prefix_transport
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma zeta : Error)
    (heps_nonneg : 0 ≤ eps)
    (hdelta_nonneg : 0 ≤ delta)
    (hgamma_nonneg : 0 ≤ gamma)
    (hzeta_nonneg : 0 ≤ zeta)
    (hzeta_le : zeta ≤ 1)
    (family : IdxPolyFamily params ι)
    {k i : ℕ} (hi : i < k) (hi0 : i ≠ 0)
    (hcomm : ∀ j : ℕ, 2 ≤ j →
      CommuteGHalfSandwichStatement params strategy.state family
        gamma zeta j)
    (hmovedEndpoint :
      ConsRel strategy.state
        (uniformDistribution (SandwichedLineQuestion params k))
        (ldSandwichLineOnePointPrefixMovedFamily params family hi)
        (ldSandwichLineOnePointRightFamily params strategy family k i)
        (zeta + Real.sqrt (8 * (params.m : Error) * min eps 1 + 4 * min delta 1))) :
    ConsRel strategy.state
      (uniformDistribution (SandwichedLineQuestion params k))
      (ldSandwichLineOnePointLeftFamily params strategy family k i)
      (ldSandwichLineOnePointRightFamily params strategy family k i)
      (ldSandwichLineOnePointError params eps delta gamma zeta k) := by
  have hadjointRawCore :=
    ldSandwichLineOnePoint_adjointRawCommutation_qSDDCore_bound
      params strategy family gamma zeta hcomm hi hi0
  have facts : LdSandwichLineOnePointAdjointRawCoreBound params strategy family gamma zeta hi :=
    { bound := hadjointRawCore }
  have hprefixBound := ldSandwichLineOnePoint_matchMass_lower_bound
    params strategy eps delta gamma zeta
    heps_nonneg hdelta_nonneg hgamma_nonneg hzeta_nonneg hzeta_le
    family hi hi0 facts hmovedEndpoint
  exact ⟨by
    simpa [ldSandwichLineOnePointLeftFamily_eq_prefixOriginal params strategy family hi]
      using hprefixBound⟩

/-- Cauchy-Schwarz sandwich elimination for one-point consistency.

Given the half-sandwich commutation bound from `commuteGHalfSandwich`, performs
the Cauchy-Schwarz + measurement-completeness argument that converts the
sandwiched operator distance into a one-point consistency bound.

Paper reference: `lem:ld-sandwich-line-one-point` proof in
`ld-pasting.tex` lines 931-1036.

Steps:
1. Simplify by summing out indices `> i` using measurement completeness
2. Apply Cauchy-Schwarz with `commuteGHalfSandwich` to move `Ghat_1` left
3. Apply Cauchy-Schwarz again to move `Ghat_1` right
4. Eliminate `Ghat_<i` product using measurement completeness
5. Reduce to the single-slice bound `eq:ld-gbcon` -/
lemma ldSandwichLineOnePoint_core_of_axis_self
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma zeta : Error)
    (haxis : strategy.axisParallelFailureProbability ≤ eps)
    (hself : strategy.selfConsistencyFailureProbability ≤ delta)
    (hgamma_nonneg : 0 ≤ gamma)
    (hzeta_le : zeta ≤ 1)
    (family : IdxPolyFamily params ι)
    (hcons : family.ConsistentWithPoints strategy zeta)
    (hcomm : ∀ j : ℕ, 2 ≤ j →
      CommuteGHalfSandwichStatement params strategy.state family
        gamma zeta j)
    (k i : ℕ) (hi : i < k) :
    ConsRel strategy.state
      (uniformDistribution (SandwichedLineQuestion params k))
      (ldSandwichLineOnePointLeftFamily params strategy family k i)
      (ldSandwichLineOnePointRightFamily params strategy family k i)
      (ldSandwichLineOnePointError params eps delta gamma zeta k) := by
  have heps_nonneg : 0 ≤ eps := by
    exact le_trans
      (bipartiteConsError_nonneg strategy.state
        (uniformDistribution (AxisParallelTestSample params.next))
        (axisParallelPointAnswerFamily strategy)
        (axisParallelLineAnswerFamily strategy))
      haxis
  have hdelta_nonneg : 0 ≤ delta := by
    exact le_trans
      (bipartiteSSCError_nonneg strategy.state
        (uniformDistribution (Point params.next))
        (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement))
      hself
  have hzeta_nonneg : 0 ≤ zeta := by
    exact le_trans
      (bipartiteConsError_nonneg strategy.state
        (uniformDistribution (Point params.next))
        (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
        family.evaluatedAtNextPoint)
      hcons.pointConsistency.offDiagonalBound
  by_cases hi0 : i = 0
  · subst i
    have hk_pos : 1 ≤ k := Nat.succ_le_of_lt hi
    let eps' : Error := min eps 1
    let delta' : Error := min delta 1
    have haxis_le_one : strategy.axisParallelFailureProbability ≤ 1 := by
      simpa [SymStrat.axisParallelFailureProbability] using
        bipartiteConsError_uniform_le_one strategy.state strategy.isNormalized
          (axisParallelPointAnswerFamily strategy)
          (axisParallelLineAnswerFamily strategy)
    have hself_le_one : strategy.selfConsistencyFailureProbability ≤ 1 := by
      simpa [SymStrat.selfConsistencyFailureProbability] using
        bipartiteSSCError_uniform_le_one strategy.state strategy.isNormalized
          (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
    have haxis_small : strategy.axisParallelFailureProbability ≤ eps' :=
      le_min haxis haxis_le_one
    have hself_small : strategy.selfConsistencyFailureProbability ≤ delta' :=
      le_min hself hself_le_one
    have hend := ldSandwichLineOnePoint_endpoint_ldGbcon_lift_of_axis_self
      params strategy eps' delta' zeta haxis_small hself_small family hcons k 0 hi
    have hzero :
        ConsRel strategy.state
          (uniformDistribution (SandwichedLineQuestion params k))
          (ldSandwichLineOnePointLeftFamily params strategy family k 0)
          (ldSandwichLineOnePointRightFamily params strategy family k 0)
          (zeta + Real.sqrt (8 * (params.m : Error) * eps' + 4 * delta')) := by
      simpa [ldSandwichLineOnePointLeftFamily_zero_eq_endpoint params strategy family hi,
        eps', delta'] using hend
    exact ConsRel.mono
      (ldSandwichLineOnePoint_endpoint_error_le params eps delta gamma zeta k hk_pos
        heps_nonneg hdelta_nonneg hgamma_nonneg hzeta_nonneg hzeta_le)
      hzero
  · /-
    Remaining branch: the paper's two Cauchy-Schwarz transports across the nonempty
    prefix `Ghat_<i`, followed by the same endpoint reduction used above.
    -/
    let eps' : Error := min eps 1
    let delta' : Error := min delta 1
    have haxis_le_one : strategy.axisParallelFailureProbability ≤ 1 := by
      simpa [SymStrat.axisParallelFailureProbability] using
        bipartiteConsError_uniform_le_one strategy.state strategy.isNormalized
          (axisParallelPointAnswerFamily strategy)
          (axisParallelLineAnswerFamily strategy)
    have hself_le_one : strategy.selfConsistencyFailureProbability ≤ 1 := by
      simpa [SymStrat.selfConsistencyFailureProbability] using
        bipartiteSSCError_uniform_le_one strategy.state strategy.isNormalized
          (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
    have haxis_small : strategy.axisParallelFailureProbability ≤ eps' :=
      le_min haxis haxis_le_one
    have hself_small : strategy.selfConsistencyFailureProbability ≤ delta' :=
      le_min hself hself_le_one
    have hmovedEndpoint := ldSandwichLineOnePointPrefixMoved_consRel_endpoint_of_axis_self
      params strategy eps' delta' zeta haxis_small hself_small family hcons hi
    have hmovedEndpoint' :
        ConsRel strategy.state
          (uniformDistribution (SandwichedLineQuestion params k))
          (ldSandwichLineOnePointPrefixMovedFamily params family hi)
          (ldSandwichLineOnePointRightFamily params strategy family k i)
          (zeta + Real.sqrt (8 * (params.m : Error) * min eps 1 +
            4 * min delta 1)) := by
      simpa [eps', delta'] using hmovedEndpoint
    exact ldSandwichLineOnePoint_nonzero_prefix_transport
      params strategy eps delta gamma zeta
      heps_nonneg hdelta_nonneg hgamma_nonneg hzeta_nonneg hzeta_le
      family hi hi0 hcomm hmovedEndpoint'

/-- Internal form of `lem:ld-sandwich-line-one-point` after applying
`cor:G-hat-facts`.

**Source:** The proof in `references/ldt-paper/ld-pasting.tex:956-1074` uses
the half-sandwich commutation estimates obtained from `cor:G-hat-facts`.  The
  paper-facing theorem `ldSandwichLineOnePoint` below derives those estimates
  from the source hypotheses. -/
lemma ldSandwichLineOnePoint_ofGHatFacts_of_axis_self
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma zeta : Error)
    (haxis : strategy.axisParallelFailureProbability ≤ eps)
    (hself_good : strategy.selfConsistencyFailureProbability ≤ delta)
    (hgamma_nonneg : 0 ≤ gamma)
    (hzeta_le : zeta ≤ 1)
    (family : IdxPolyFamily params ι)
    (hcons : family.ConsistentWithPoints strategy zeta)
    (hfacts : GHatFactsStatement params strategy.state family gamma zeta)
    (k i : ℕ)
    (hi : i < k) :
    LdSandwichLineOnePointStatement params strategy family
        eps delta gamma zeta k i := by
  have hcomm :
      ∀ j : ℕ, 2 ≤ j →
        CommuteGHalfSandwichStatement params strategy.state family
          gamma zeta j := by
    intro j hj
    exact commuteGHalfSandwich_ofGHatFacts params strategy.state family gamma zeta
      j hj hzeta_le hfacts
  exact ⟨ldSandwichLineOnePoint_core_of_axis_self params strategy eps delta gamma zeta
    haxis hself_good hgamma_nonneg hzeta_le family hcons hcomm k i hi⟩

/-- Internal form of `lem:ld-sandwich-line-one-point` after applying
`cor:G-hat-facts`.

This source-facing statement retains the usual good-strategy hypothesis. -/
lemma ldSandwichLineOnePoint_ofGHatFacts
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma zeta : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (_hgamma_le : gamma ≤ 1)
    (hzeta_le : zeta ≤ 1)
    (_hdq_le : params.d ≤ params.q)
    (family : IdxPolyFamily params ι)
    (hcons : family.ConsistentWithPoints strategy zeta)
    (_hself : family.StronglySelfConsistent strategy.state zeta)
    (_hbound : IdxPolyFamily.SliceBoundednessInput strategy family zeta)
    (hfacts : GHatFactsStatement params strategy.state family gamma zeta)
    (k i : ℕ)
    (hi : i < k) :
    LdSandwichLineOnePointStatement params strategy family
        eps delta gamma zeta k i := by
  have hgamma_nonneg : 0 ≤ gamma :=
    gamma_nonneg_of_isGood params.next strategy hgood
  exact ldSandwichLineOnePoint_ofGHatFacts_of_axis_self params strategy eps delta gamma zeta
    hgood.axisParallelTest hgood.selfConsistencyTest hgamma_nonneg hzeta_le family hcons
    hfacts k i hi

/-- `lem:ld-sandwich-line-one-point`, source-facing form. -/
lemma ldSandwichLineOnePoint
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma zeta : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (hgamma_le : gamma ≤ 1)
    (hzeta_le : zeta ≤ 1)
    (hdq_le : params.d ≤ params.q)
    (family : IdxPolyFamily params ι)
    (hcons : family.ConsistentWithPoints strategy zeta)
    (hself : family.StronglySelfConsistent strategy.state zeta)
    (hbound : IdxPolyFamily.SliceBoundednessInput strategy family zeta)
    (k i : ℕ)
    (hi : i < k) :
    LdSandwichLineOnePointStatement params strategy family
        eps delta gamma zeta k i := by
  have hgamma_nonneg : 0 ≤ gamma :=
    gamma_nonneg_of_isGood params.next strategy hgood
  have hzeta_nonneg : 0 ≤ zeta :=
    IdxPolyFamily.zeta_nonneg_of_consistentWithPoints strategy family hcons
  have hfacts : GHatFactsStatement params strategy.state family gamma zeta :=
    gHatFacts params strategy family eps delta gamma zeta
      hgamma_nonneg hgamma_le hzeta_nonneg hzeta_le hdq_le
      hgood hcons hself hbound
  exact ldSandwichLineOnePoint_ofGHatFacts params strategy eps delta gamma zeta
    hgood hgamma_le hzeta_le hdq_le family hcons hself hbound hfacts k i hi

end MIPStarRE.LDT.Pasting
