/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Basic.SubMeasurementFamilies
public import LeanPool.AldousLyons.MIPStarRE.LDT.MakingMeasurementsProjective.Orthonormalization
public import LeanPool.AldousLyons.MIPStarRE.LDT.Preliminaries.SelfConsistency.DataProcessing
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.Thresholds.Final
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.Statements
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.Results.CommonHelpers
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.Results.HelperCompleteness.Bracketed
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.Results.HelperSSC.Assembly
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.Results.BoundednessTransport.BoundednessGap
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.Results.SelfImprovementTop.FinalFields
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.AddInUFullStatement

/-!
# Self-improvement theorem variants

The main `selfImprovementHelper` and the `selfImprovement` theorem corresponding
to `thm:self-improvement` in the blueprint.

## Contents

- **selfImprovementHelper** — `lem:self-improvement-helper`, with the paper's
  input consistency hypothesis and four helper conclusions.
- **self_improvement_helper_with_slackness** — companion helper producing the
  slackness-carrying helper conclusion from the Section 9 SDP statement.
- **selfImprovement** — the statement corresponding to `thm:self-improvement`.

## References

- `references/ldt-paper/self_improvement.tex`
- `blueprint/src/chapter/ch07_self_improvement.tex`
-/

@[expose] public section

namespace MIPStarRE.LDT.SelfImprovement

open MIPStarRE.LDT
open MIPStarRE.LDT.ExpansionHypercubeGraph
open MIPStarRE.LDT.GlobalVariance
open MIPStarRE.LDT.MakingMeasurementsProjective
open scoped BigOperators MatrixOrder Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional form of the helper lemma from a slackness-carrying SDP
conclusion.

This is the companion to `selfImprovementHelper` when the Section 9
strong-duality conclusion has already been supplied as
`SdpStatementWithSlackness`.  The helper output therefore carries the
complementary-slackness equations needed by the helper-completeness chain. -/
lemma self_improvement_helper_with_slackness_of_sdp_statement_with_slackness
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma : Error)
    (hsdp : SdpStatementWithSlackness params strategy)
    (hgood : strategy.IsGood eps delta gamma)
    (_nu : Error)
    -- These arguments keep the slackness-carrying conclusion aligned with the
    -- helper theorem; the constructed SDP measurement is independent of `G`.
    (_G : Measurement (Polynomial params) ι) :
    ∃ T : Measurement (Polynomial params) ι,
      ∃ H : SubMeas (Polynomial params) ι, ∃ Z : MIPStarRE.Quantum.Op ι,
        SelfImprovementHelperConclusionWithSlackness params strategy T H Z eps delta := by
  obtain ⟨T, Z, hsdpPair⟩ := hsdp.witness
  let Hhat : SubMeas (Polynomial params) ι :=
    averagedSandwichedPolynomialSubMeas params strategy T.toSubMeas
  refine ⟨T, Hhat, Z, ?_⟩
  refine
    { toHelperConclusion := ?_
      complementarySlackness := ?_ }
  · refine
      { sdpWitness := ?_
        averagedConstruction := rfl
        addInUVarianceBound := ?_ }
    · exact hsdpPair.toSdpOptimalPair
    · exact addInU (ι := ι) params strategy eps delta gamma hgood T
  · intro g
    exact hsdpPair.complementarySlackness g

/-- Helper lemma driven by the Section 9 SDP statement with complementary
slackness.

This applies the Section 9 statement `sdp_statement_with_slackness`, which
records the strong-duality conclusion with complementary slackness. -/
lemma self_improvement_helper_with_slackness
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (nu : Error)
    (G : Measurement (Polynomial params) ι) :
    ∃ T : Measurement (Polynomial params) ι,
      ∃ H : SubMeas (Polynomial params) ι, ∃ Z : MIPStarRE.Quantum.Op ι,
        SelfImprovementHelperConclusionWithSlackness params strategy T H Z eps delta :=
  self_improvement_helper_with_slackness_of_sdp_statement_with_slackness
    params strategy eps delta gamma
    (sdp_statement_with_slackness (ι := ι) params strategy)
    hgood nu G

/-- Paper origin: `references/ldt-paper/self_improvement.tex:24-60`
(`\label{lem:self-improvement-helper}`).

Self-improvement helper lemma for a polynomial measurement `G` consistent with
the point measurement. It produces a polynomial submeasurement `H` and a
positive semidefinite witness `Z` satisfying the four conclusions of the paper:
completeness, consistency with `A`, strong self-consistency, and boundedness.
The boundedness conclusion is split into positivity of `Z`, pointwise domination
of the averaged point measurement, and the state-dependent gap estimate.  The
strong-self-consistency branch is proved in this file and is not exposed as an
additional public hypothesis. -/
lemma selfImprovementHelper
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (nu : Error)
    (G : Measurement (Polynomial params) ι)
    (hcons :
      ConsRel strategy.state (uniformDistribution (Point params))
        (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
        (polynomialEvaluationFamily params G.toSubMeas) nu) :
    ∃ H : SubMeas (Polynomial params) ι, ∃ Z : MIPStarRE.Quantum.Op ι,
      SelfImprovementHelperStatement params strategy H Z eps delta nu := by
  rcases self_improvement_helper_with_slackness params strategy eps delta gamma
      hgood nu G with
    ⟨T, Hhat, Z, hhelperWithSlackness⟩
  let hhelper : SelfImprovementHelperConclusion params strategy T Hhat Z eps delta :=
    hhelperWithSlackness.toHelperConclusion
  have heps : 0 ≤ eps := eps_nonneg_of_isGood params strategy hgood
  have hdelta : 0 ≤ delta := delta_nonneg_of_isGood params strategy hgood
  have hpointSSC :
      BipartiteSSCRel strategy.state (uniformDistribution (Point params))
        (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement) delta := by
    exact ⟨by
      simpa [SymStrat.selfConsistencyFailureProbability] using
        hgood.selfConsistencyTest⟩
  have haddInUFull : AddInUFullStatement params strategy T eps delta :=
    addInUFullStatement_of_isGood (ι := ι) params strategy eps delta gamma hgood T
  have hpointTransfer :
      |addInULeftQuantity params strategy
          (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
          Hhat
          (pointConsistencyAddInUSelection params) -
        addInURightQuantity params strategy
          (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
          T.toSubMeas
          (pointConsistencyAddInUSelection params)| ≤ addInUError params eps delta := by
    have htransfer :=
      haddInUFull.selectionDependentTransfer
        (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
        (pointConsistencyAddInUSelection params)
    simpa [hhelper.averagedConstruction] using htransfer
  refine ⟨Hhat, Z, ?_⟩
  refine
    { completeness := ?_
      pointConsistency := ?_
      strongSelfConsistency := ?_
      positiveSemidefiniteWitness := hhelper.sdpWitness.dualPositive
      dualDominatesAveragedPoint := hhelper.sdpWitness.dualFeasible
      boundednessGap := ?_ }
  · exact
      helper_completeness_of_self_consistency_helper_slackness_input_consistency
        params strategy G eps delta nu heps hdelta hhelperWithSlackness hpointSSC hcons
  · exact
      helper_point_consistency_of_pointConsistencyAddInU_transfer
        params strategy eps delta heps hdelta hpointTransfer
  · by_cases hd_le_q : (params.d : Error) ≤ (params.q : Error)
    · have hlocal :
          (∑ g : Polynomial params,
            localVarianceDeviationAtPolynomial params strategy strategy.state T.toSubMeas g) ≤
            localVarianceOfPointsError params eps delta :=
        localVarianceDeviation_sum_le_localVarianceOfPointsError
          params strategy eps delta gamma hgood T.toSubMeas
      have hclone :
          |helperDeleteAQuantity params strategy T.toSubMeas -
            helperDeleteAClonedQuantity params strategy T.toSubMeas| ≤
              Real.sqrt (selfImprovementVarianceError params eps delta) :=
        helperDeleteAQuantity_abs_sub_clonedQuantity_le_sqrt
          params strategy eps delta T.toSubMeas hlocal
      have hmove :
          |helperDeleteAClonedQuantity params strategy T.toSubMeas -
            helperMoveOverVQuantity params strategy T.toSubMeas| ≤
              Real.sqrt (2 * delta) :=
        helperDeleteAClonedQuantity_abs_sub_moveOverVQuantity_le_sqrt_two_delta
          params strategy delta T.toSubMeas hpointSSC
      have hsscBounds :
          HelperStrongSelfConsistencyBounds params strategy T Hhat eps delta :=
        helper_ssc_bounds_of_scalarTransports_pointTransfer
          params strategy eps delta hhelper hpointSSC hlocal hclone hmove
          (fun h => helper_slackness_eq_of_helper_with_slackness
            params strategy eps delta hhelperWithSlackness h)
          hpointTransfer
      exact
        helper_strong_self_consistency_of_helper_conclusion
          params strategy eps delta heps hdelta hd_le_q hhelper hsscBounds
    · have hhelperError_ge_one : 1 ≤ selfImprovementHelperError params eps delta := by
        have hdq_ge_one : 1 ≤ ((params.d : Error) / (params.q : Error)) := by
          exact (one_le_div₀ params.q_cast_pos).2 (le_of_lt (lt_of_not_ge hd_le_q))
        have hsqrt_dq_ge_one : 1 ≤ Real.sqrt ((params.d : Error) / (params.q : Error)) := by
          have hdq_nonneg : 0 ≤ ((params.d : Error) / (params.q : Error)) :=
            d_q_ratio_nonneg params
          have hsqrt_nonneg : 0 ≤ Real.sqrt ((params.d : Error) / (params.q : Error)) :=
            Real.sqrt_nonneg _
          have hsq :
              Real.sqrt ((params.d : Error) / (params.q : Error)) *
                Real.sqrt ((params.d : Error) / (params.q : Error)) =
                ((params.d : Error) / (params.q : Error)) := by
            simpa [sq] using Real.sq_sqrt hdq_nonneg
          nlinarith
        have hsqrt_eps_nn : 0 ≤ Real.sqrt eps := Real.sqrt_nonneg _
        have hsqrt_delta_nn : 0 ≤ Real.sqrt delta := Real.sqrt_nonneg _
        rw [selfImprovementHelperError_eq]
        nlinarith [one_le_m_cast params, hsqrt_dq_ge_one, hsqrt_eps_nn, hsqrt_delta_nn]
      have hmatch_nonneg : 0 ≤ qBipartiteMatchMass strategy.state Hhat Hhat := by
        unfold qBipartiteMatchMass
        exact Finset.sum_nonneg fun h _ =>
          ev_nonneg_of_psd strategy.state _ <|
            opTensor_nonneg (Hhat.outcome_pos h) (Hhat.outcome_pos h)
      have hmass_le_one : subMeasMass strategy.state Hhat.liftLeft ≤ 1 := by
        unfold subMeasMass SubMeas.liftLeft
        have hle : leftTensor (ι₂ := ι) Hhat.total ≤
            (1 : MIPStarRE.Quantum.Op (ι × ι)) :=
          leftTensor_le_one (ι₂ := ι) Hhat.total_le_one
        simpa [ev_one_of_isNormalized strategy.state strategy.isNormalized] using
          ev_mono strategy.state _ _ hle
      have hssc_defect_le_one : qBipartiteSSCDefect strategy.state Hhat ≤ 1 := by
        unfold qBipartiteSSCDefect
        have hinner :
            subMeasMass strategy.state Hhat.liftLeft -
                qBipartiteMatchMass strategy.state Hhat Hhat ≤ 1 := by
          linarith
        exact max_le_iff.mpr ⟨by positivity, hinner⟩
      have hssc_le_one :
          bipartiteSSCError strategy.state (uniformDistribution Unit)
            (constSubMeasFamily Hhat) ≤ 1 := by
        simpa [bipartiteSSCError, avgOver, uniformDistribution, constSubMeasFamily] using
          hssc_defect_le_one
      exact ⟨le_trans hssc_le_one hhelperError_ge_one⟩
  · exact
      helper_boundedness_gap_le_selfImprovementHelperError_of_helper_outputs
        params strategy eps delta heps hdelta hhelper hpointSSC
        (fun h => (hhelperWithSlackness.complementarySlackness h).symm)
        hpointTransfer

/-- Internal large-error fallback for `selfImprovement`.

When the literal threshold `selfImprovementError` is at least `1`, the paper
conclusion is trivial: take the zero projective submeasurement and the identity
dual witness. -/
lemma selfImprovement_of_error_ge_one
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma nu : Error)
    (_hgood : strategy.IsGood eps delta gamma)
    (G : Measurement (Polynomial params) ι)
    (herror_ge_one : 1 ≤ selfImprovementError params eps delta)
    (hnu_nonneg : 0 ≤ nu) :
    ∃ H : ProjSubMeas (Polynomial params) ι, ∃ Z : MIPStarRE.Quantum.Op ι,
      SelfImprovementConclusion params strategy G H Z eps delta gamma nu := by
  let H : ProjSubMeas (Polynomial params) ι := zeroProjSubMeas
  let Z : MIPStarRE.Quantum.Op ι := 1
  have herror_nonneg : 0 ≤ selfImprovementError params eps delta := by
    linarith
  refine ⟨H, Z, ?_⟩
  refine
    { completeness := ?_
      pointConsistency := ?_
      selfCloseness := ?_
      positiveSemidefiniteWitness := ?_
      dualDominatesAveragedPoint := ?_
      projectiveResidualBound := ?_ }
  · refine ⟨?_⟩
    have hbound : (1 - nu) - selfImprovementError params eps delta ≤ 0 := by
      linarith
    have hmass_zero : subMeasMass strategy.state H.toSubMeas.liftLeft = 0 := by
      simp [H, subMeasMass, zeroProjSubMeas, SubMeas.liftLeft, leftTensor,
        ev_zero]
    rw [hmass_zero]
    linarith
  · exact
      ConsRel.mono herror_ge_one
        ⟨bipartiteConsError_uniform_le_one strategy.state strategy.isNormalized
          (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
          (polynomialEvaluationFamily params H.toSubMeas)⟩
  · refine ⟨?_⟩
    have hsdd_zero :
        sddError strategy.state (uniformDistribution Unit)
          (constSubMeasFamily (leftPlacedSubMeas (ιB := ι) H.toSubMeas))
          (constSubMeasFamily (rightPlacedSubMeas (ιA := ι) H.toSubMeas)) = 0 := by
      simp [H, zeroProjSubMeas, constSubMeasFamily, leftPlacedSubMeas,
        rightPlacedSubMeas, sddError, avgOver, uniformDistribution, qSDD,
        qSDDCore, leftTensor, rightTensor, ev_zero]
    rw [hsdd_zero]
    exact herror_nonneg
  · simp [Z]
  · intro g
    simpa [Z, sdpDualSlackOperator] using
      (sub_nonneg.mpr (averagedPointOperator_le_one params strategy g))
  · have hgap_one : projectiveBoundednessGap params strategy H Z = 1 := by
      simp [H, Z, projectiveBoundednessGap, projectiveResidualOperator,
        zeroProjSubMeas, leftTensor, rightTensor,
        ev_one_of_isNormalized strategy.state strategy.isNormalized]
    rw [hgap_one]
    exact herror_ge_one

private lemma orthonormalization_totalMass_difference
    (params : Parameters) [FieldModel params.q] (strategy : SymStrat params ι)
    (eps delta : Error) (H : ProjSubMeas (Polynomial params) ι)
    (Hhat : SubMeas (Polynomial params) ι)
    (hhelperSSC : BipartiteSSCRel strategy.state (uniformDistribution Unit)
      (constSubMeasFamily Hhat) (selfImprovementHelperError params eps delta))
    (horth : SDDRel strategy.state (uniformDistribution Unit)
      (constSubMeasFamily Hhat.liftLeft) (constSubMeasFamily H.toSubMeas.liftLeft)
      (orthonormalizationError (selfImprovementHelperError params eps delta))) :
    |ev strategy.state (rightTensor (ι₁ := ι) H.toSubMeas.total) -
      ev strategy.state (rightTensor (ι₁ := ι) Hhat.total)| ≤
        selfImprovementHelperError params eps delta +
          2 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta) := by
  have hprojectiveUpperGap :
      ev strategy.state (rightTensor (ι₁ := ι) H.toSubMeas.total) -
        ev strategy.state (rightTensor (ι₁ := ι) Hhat.total) ≤
          2 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta) := by
    let Pconst : IdxProjSubMeas Unit (Polynomial params) (ι × ι) :=
      fun _ => ProjSubMeas.liftLeft H
    have hcomp :
        Preliminaries.CompTransferStmt strategy.state
          (uniformDistribution Unit)
          (constSubMeasFamily Hhat.liftLeft)
          Pconst
          (selfImprovementOrthogonalizationError params eps delta) := by
      apply Preliminaries.completenessTransferProjectiveP
        strategy.state (uniformDistribution Unit) strategy.isNormalized
        (uniformDistribution_weight_sum_le_one Unit)
        (constSubMeasFamily Hhat.liftLeft)
        Pconst
        (selfImprovementOrthogonalizationError params eps delta)
      change SDDRel strategy.state (uniformDistribution Unit)
        (constSubMeasFamily Hhat.liftLeft)
        (constSubMeasFamily H.toSubMeas.liftLeft)
        (orthonormalizationError (selfImprovementHelperError params eps delta))
      exact horth
    have hleft :
        ev strategy.state (leftTensor (ι₂ := ι) Hhat.total) ≥
          ev strategy.state (leftTensor (ι₂ := ι) H.toSubMeas.total) -
            2 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta) := by
      simpa [idxSubMeasMass, avgOver, uniformDistribution, subMeasMass,
        constSubMeasFamily, Pconst, IdxProjSubMeas.toIdxSubMeas,
        ProjSubMeas.liftLeft, SubMeas.liftLeft, mkLeftPlacedSubMeas_total] using
        hcomp.completenessTransfer
    have hleft' :
        ev strategy.state (leftTensor (ι₂ := ι) H.toSubMeas.total) -
          ev strategy.state (leftTensor (ι₂ := ι) Hhat.total) ≤
            2 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta) := by
      linarith
    rw [strategy.permInvState.swap_ev H.toSubMeas.total,
      strategy.permInvState.swap_ev Hhat.total] at hleft'
    exact hleft'
  have hhelperUpperGap :
      ev strategy.state (rightTensor (ι₁ := ι) Hhat.total) -
        ev strategy.state (rightTensor (ι₁ := ι) H.toSubMeas.total) ≤
          selfImprovementHelperError params eps delta +
            2 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta) := by
    have horthIdx :
        SDDRel strategy.state (uniformDistribution Unit)
          (IdxSubMeas.liftLeft (constSubMeasFamily Hhat))
          (IdxSubMeas.liftLeft (constSubMeasFamily H.toSubMeas))
          (selfImprovementOrthogonalizationError params eps delta) := by
      change SDDRel strategy.state (uniformDistribution Unit)
        (constSubMeasFamily Hhat.liftLeft)
        (constSubMeasFamily H.toSubMeas.liftLeft)
        (orthonormalizationError (selfImprovementHelperError params eps delta))
      exact horth
    have hcomp :=
      Preliminaries.completenessTransferSelfConsistentA
        strategy.state strategy.permInvState strategy.isNormalized
        (uniformDistribution Unit)
        (uniformDistribution_weight_sum_le_one Unit)
        (constSubMeasFamily Hhat)
        (constSubMeasFamily H.toSubMeas)
        (selfImprovementHelperError params eps delta)
        (selfImprovementOrthogonalizationError params eps delta)
        hhelperSSC horthIdx
    have hleft :
        ev strategy.state (leftTensor (ι₂ := ι) H.toSubMeas.total) ≥
          ev strategy.state (leftTensor (ι₂ := ι) Hhat.total) -
            selfImprovementHelperError params eps delta -
              2 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta) := by
      simpa [idxSubMeasMass, avgOver, uniformDistribution, subMeasMass,
        constSubMeasFamily, IdxSubMeas.liftLeft, SubMeas.liftLeft,
        mkLeftPlacedSubMeas_total] using hcomp
    have hleft' :
        ev strategy.state (leftTensor (ι₂ := ι) Hhat.total) -
          ev strategy.state (leftTensor (ι₂ := ι) H.toSubMeas.total) ≤
            selfImprovementHelperError params eps delta +
              2 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta) := by
      linarith
    rw [strategy.permInvState.swap_ev Hhat.total,
      strategy.permInvState.swap_ev H.toSubMeas.total] at hleft'
    exact hleft'
  have hhelperError_nonneg :
      0 ≤ selfImprovementHelperError params eps delta :=
    selfImprovementHelperError_nonneg params eps delta
  have hTotalDiff :
      |ev strategy.state (rightTensor (ι₁ := ι) H.toSubMeas.total) -
        ev strategy.state (rightTensor (ι₁ := ι) Hhat.total)| ≤
          selfImprovementHelperError params eps delta +
            2 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta) := by
    refine abs_le.mpr ?_
    constructor
    · linarith [hhelperUpperGap]
    · linarith [hprojectiveUpperGap, hhelperError_nonneg]
  exact hTotalDiff

private theorem selfImprovement_of_small_parameters
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma nu : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (G : Measurement (Polynomial params) ι)
    (hcons : ConsRel strategy.state (uniformDistribution (Point params))
      (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
      (polynomialEvaluationFamily params G.toSubMeas) nu)
    (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (heps_le_one : eps ≤ 1) (hdelta_le_one : delta ≤ 1)
    (hd_le_q : (params.d : Error) ≤ (params.q : Error)) :
    ∃ H : ProjSubMeas (Polynomial params) ι, ∃ Z : MIPStarRE.Quantum.Op ι,
      SelfImprovementConclusion params strategy G H Z eps delta gamma nu := by
  rcases self_improvement_helper_with_slackness params strategy eps delta gamma
      hgood nu G with
    ⟨T, Hhat, Z, hhelperWithSlackness⟩
  let hhelper : SelfImprovementHelperConclusion params strategy T Hhat Z eps delta :=
    hhelperWithSlackness.toHelperConclusion
  have hpointSSC :
      BipartiteSSCRel strategy.state (uniformDistribution (Point params))
        (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement) delta := by
    exact ⟨by
      simpa [SymStrat.selfConsistencyFailureProbability] using
        hgood.selfConsistencyTest⟩
  have haddInUFull : AddInUFullStatement params strategy T eps delta :=
    addInUFullStatement_of_isGood (ι := ι) params strategy eps delta gamma hgood T
  have htransfer :
      |addInULeftQuantity params strategy
          (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
          Hhat
          (pointConsistencyAddInUSelection params) -
        addInURightQuantity params strategy
          (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
          T.toSubMeas
          (pointConsistencyAddInUSelection params)| ≤
        addInUError params eps delta := by
    have htransfer :=
      haddInUFull.selectionDependentTransfer
        (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
        (pointConsistencyAddInUSelection params)
    simpa [hhelper.averagedConstruction] using htransfer
  have hhelperCompleteness :
      CompletenessAtLeast strategy.state Hhat.liftLeft
        ((1 - nu) - selfImprovementHelperError params eps delta) :=
    helper_completeness_of_self_consistency_helper_slackness_input_consistency
      params strategy G eps delta nu heps hdelta hhelperWithSlackness hpointSSC hcons
  have hlocal :
      (∑ g : Polynomial params,
        localVarianceDeviationAtPolynomial params strategy strategy.state
          T.toSubMeas g) ≤
        localVarianceOfPointsError params eps delta :=
    localVarianceDeviation_sum_le_localVarianceOfPointsError
      params strategy eps delta gamma hgood T.toSubMeas
  have hclone :
      |helperDeleteAQuantity params strategy T.toSubMeas -
        helperDeleteAClonedQuantity params strategy T.toSubMeas| ≤
          Real.sqrt (selfImprovementVarianceError params eps delta) :=
    helperDeleteAQuantity_abs_sub_clonedQuantity_le_sqrt
      params strategy eps delta T.toSubMeas hlocal
  have hmove :
      |helperDeleteAClonedQuantity params strategy T.toSubMeas -
        helperMoveOverVQuantity params strategy T.toSubMeas| ≤
          Real.sqrt (2 * delta) :=
    helperDeleteAClonedQuantity_abs_sub_moveOverVQuantity_le_sqrt_two_delta
      params strategy delta T.toSubMeas hpointSSC
  have hslack :
      ∀ h : Polynomial params,
        T.toSubMeas.outcome h * averagedPointOperator params strategy h =
          T.toSubMeas.outcome h * Z :=
    fun h =>
      helper_slackness_eq_of_helper_with_slackness
        params strategy eps delta hhelperWithSlackness h
  have hsscBounds :
      HelperStrongSelfConsistencyBounds params strategy T Hhat eps delta :=
    helper_ssc_bounds_of_scalarTransports_pointTransfer
      params strategy eps delta hhelper hpointSSC hlocal hclone hmove
      hslack htransfer
  have hhelperSSC :
      BipartiteSSCRel strategy.state (uniformDistribution Unit)
        (constSubMeasFamily Hhat)
        (selfImprovementHelperError params eps delta) :=
    helper_strong_self_consistency_of_helper_conclusion
      params strategy eps delta heps hdelta hd_le_q hhelper hsscBounds
  rcases MIPStarRE.LDT.MakingMeasurementsProjective.orthonormalization
      strategy.state strategy.permInvState strategy.isNormalized
      Hhat (selfImprovementHelperError params eps delta) hhelperSSC with
    ⟨H, horth⟩
  have hTotalDiff :=
    orthonormalization_totalMass_difference params strategy eps delta H Hhat hhelperSSC horth
  have hhelperSSCPoint :
      BipartiteSSCRel strategy.state (uniformDistribution (Point params))
        (fun _ : Point params => Hhat)
        (selfImprovementHelperError params eps delta) :=
    bipartiteSSCRel_uniform_const strategy.state Hhat
      (selfImprovementHelperError params eps delta) hhelperSSC
  have horthPoint :
      SDDRel strategy.state (uniformDistribution (Point params))
        (IdxSubMeas.liftLeft (IdxProjSubMeas.toIdxSubMeas (fun _ : Point params => H)))
        (IdxSubMeas.liftLeft (fun _ : Point params => Hhat))
        (selfImprovementOrthogonalizationError params eps delta) := by
    change SDDRel strategy.state (uniformDistribution (Point params))
      (fun _ : Point params => H.toSubMeas.liftLeft)
      (fun _ : Point params => Hhat.liftLeft)
      (selfImprovementOrthogonalizationError params eps delta)
    exact sddRel_uniform_const strategy.state H.toSubMeas.liftLeft Hhat.liftLeft
      (selfImprovementOrthogonalizationError params eps delta)
      (MIPStarRE.LDT.Preliminaries.sddRel_symm strategy.state
        (uniformDistribution Unit)
        (constSubMeasFamily Hhat.liftLeft)
        (constSubMeasFamily H.toSubMeas.liftLeft)
        (selfImprovementOrthogonalizationError params eps delta) horth)
  have hdataRev :
      SDDRel strategy.state (uniformDistribution (Point params))
        ((polynomialEvaluationFamily params H.toSubMeas).liftLeft)
        ((polynomialEvaluationFamily params Hhat).liftLeft)
        (selfImprovementDataProcessingError params eps delta) := by
    rw [selfImprovementDataProcessingError_eq params eps delta]
    change SDDRel strategy.state (uniformDistribution (Point params))
      (IdxSubMeas.liftLeft
        (fun q : Point params => postprocess H.toSubMeas (fun g => g q)))
      (IdxSubMeas.liftLeft
        (fun q : Point params => postprocess Hhat (fun g => g q)))
      (8 * selfImprovementHelperError params eps delta +
        8 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta))
    exact Preliminaries.selfConsistencyImpliesDataProcessing
      strategy.state strategy.permInvState strategy.isNormalized
      (uniformDistribution (Point params))
      (uniformDistribution_weight_sum_le_one (Point params))
      (fun _ : Point params => Hhat)
      (fun _ : Point params => H)
      (selfImprovementHelperError params eps delta)
      (selfImprovementOrthogonalizationError params eps delta)
      (fun u g => g u)
      hhelperSSCPoint horthPoint
  have hdata :
      SDDRel strategy.state (uniformDistribution (Point params))
        ((polynomialEvaluationFamily params Hhat).liftLeft)
        ((polynomialEvaluationFamily params H.toSubMeas).liftLeft)
        (selfImprovementDataProcessingError params eps delta) :=
    MIPStarRE.LDT.Preliminaries.sddRel_symm strategy.state
      (uniformDistribution (Point params))
      ((polynomialEvaluationFamily params H.toSubMeas).liftLeft)
      ((polynomialEvaluationFamily params Hhat).liftLeft)
      (selfImprovementDataProcessingError params eps delta) hdataRev
  have hfinal : SelfImprovementFinalFields params strategy H Z eps delta nu :=
    final_fields_of_helper_outputs_of_total_difference
      params strategy eps delta nu
      (selfImprovementHelperError params eps delta +
        2 * Real.sqrt (selfImprovementOrthogonalizationError params eps delta))
      heps heps_le_one hdelta hdelta_le_one hd_le_q
      hhelper hhelperCompleteness hhelperSSC hpointSSC hslack htransfer
      horth hdata hTotalDiff
      (by
        have hbase :=
          final_fields_point_consistency_total_difference_error_le_selfImprovementError
            params eps delta heps heps_le_one hdelta hdelta_le_one hd_le_q
        nlinarith)
  exact ⟨H, Z,
    { completeness := hfinal.completeness
      pointConsistency := hfinal.pointConsistency
      selfCloseness := hfinal.selfCloseness
      positiveSemidefiniteWitness := hhelper.sdpWitness.dualPositive
      dualDominatesAveragedPoint := hhelper.sdpWitness.dualFeasible
      projectiveResidualBound := hfinal.projectiveResidualBound }⟩

/--
Formal statement corresponding to the blueprint theorem `thm:self-improvement`,
with the input consistency hypothesis from the LDT paper.

The theorem assumes a measurement `G` whose polynomial evaluation family is
consistent with the point measurement at error `nu`. It must produce a
projective polynomial submeasurement satisfying the four self-improvement
conclusions. The paper and blueprint impose the `(eps, delta, gamma)`-good
strategy condition as a standing hypothesis for the self-improvement section
(`blueprint/src/chapter/ch07_self_improvement.tex`, line 4); Lean records it
here as the explicit hypothesis `hgood`. The source-facing theorem remains
visible with the paper statement; the intermediate estimates are assembled by
named internal construction lemmas rather than hidden in a conditional theorem
with extra hypotheses. -/
theorem selfImprovement
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma nu : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (G : Measurement (Polynomial params) ι)
    (hcons : ConsRel strategy.state (uniformDistribution (Point params))
      (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
      (polynomialEvaluationFamily params G.toSubMeas) nu) :
    ∃ H : ProjSubMeas (Polynomial params) ι, ∃ Z : MIPStarRE.Quantum.Op ι,
      SelfImprovementConclusion params strategy G H Z eps delta gamma nu := by
  have heps : 0 ≤ eps := eps_nonneg_of_isGood params strategy hgood
  have hdelta : 0 ≤ delta := delta_nonneg_of_isGood params strategy hgood
  have hnu_nonneg : 0 ≤ nu := by
    exact le_trans
      (bipartiteConsError_nonneg strategy.state
        (uniformDistribution (Point params))
        (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
        (polynomialEvaluationFamily params G.toSubMeas))
      hcons.offDiagonalBound
  by_cases heps_le_one : eps ≤ 1
  · by_cases hdelta_le_one : delta ≤ 1
    · by_cases hd_le_q : (params.d : Error) ≤ (params.q : Error)
      · exact selfImprovement_of_small_parameters params strategy eps delta gamma nu
          hgood G hcons heps hdelta heps_le_one hdelta_le_one hd_le_q
      · have hdq_ge_one : 1 ≤ ((params.d : Error) / (params.q : Error)) := by
          exact (one_le_div₀ params.q_cast_pos).2 (le_of_lt (lt_of_not_ge hd_le_q))
        have hdq_pow_ge_one :
            1 ≤ Real.rpow ((params.d : Error) / (params.q : Error)) (1 / (32 : Error)) := by
          have hpow :=
            Real.rpow_le_rpow (show (0 : Error) ≤ 1 by positivity) hdq_ge_one
              (by positivity : 0 ≤ (1 / (32 : Error)))
          simpa using hpow
        have hsum_ge_one :
            1 ≤ finalStagePowerSum params eps delta (1 / (32 : Error)) := by
          unfold finalStagePowerSum
          have heps_pow_nonneg : 0 ≤ Real.rpow eps (1 / (32 : Error)) :=
            Real.rpow_nonneg heps _
          have hdelta_pow_nonneg : 0 ≤ Real.rpow delta (1 / (32 : Error)) :=
            Real.rpow_nonneg hdelta _
          nlinarith
        have herror_ge_one : 1 ≤ selfImprovementError params eps delta := by
          rw [selfImprovementError_eq_finalStagePowerSum]
          nlinarith [one_le_m_cast params, hsum_ge_one]
        exact selfImprovement_of_error_ge_one
          params strategy eps delta gamma nu hgood G herror_ge_one hnu_nonneg
    · have hdelta_ge_one : 1 ≤ delta := le_of_lt (lt_of_not_ge hdelta_le_one)
      have hdelta_pow_ge_one : 1 ≤ Real.rpow delta (1 / (32 : Error)) := by
        have hpow :=
          Real.rpow_le_rpow (show (0 : Error) ≤ 1 by positivity) hdelta_ge_one
            (by positivity : 0 ≤ (1 / (32 : Error)))
        simpa using hpow
      have hsum_ge_one : 1 ≤ finalStagePowerSum params eps delta (1 / (32 : Error)) := by
        unfold finalStagePowerSum
        have heps_pow_nonneg : 0 ≤ Real.rpow eps (1 / (32 : Error)) :=
          Real.rpow_nonneg heps _
        have hdq_pow_nonneg :
            0 ≤ Real.rpow ((params.d : Error) / (params.q : Error)) (1 / (32 : Error)) :=
          Real.rpow_nonneg (d_q_ratio_nonneg params) _
        nlinarith
      have herror_ge_one : 1 ≤ selfImprovementError params eps delta := by
        rw [selfImprovementError_eq_finalStagePowerSum]
        nlinarith [one_le_m_cast params, hsum_ge_one]
      exact selfImprovement_of_error_ge_one
        params strategy eps delta gamma nu hgood G herror_ge_one hnu_nonneg
  · have heps_ge_one : 1 ≤ eps := le_of_lt (lt_of_not_ge heps_le_one)
    have heps_pow_ge_one : 1 ≤ Real.rpow eps (1 / (32 : Error)) := by
      have hpow :=
        Real.rpow_le_rpow (show (0 : Error) ≤ 1 by positivity) heps_ge_one
          (by positivity : 0 ≤ (1 / (32 : Error)))
      simpa using hpow
    have hsum_ge_one : 1 ≤ finalStagePowerSum params eps delta (1 / (32 : Error)) := by
      unfold finalStagePowerSum
      have hdelta_pow_nonneg : 0 ≤ Real.rpow delta (1 / (32 : Error)) :=
        Real.rpow_nonneg hdelta _
      have hdq_pow_nonneg :
          0 ≤ Real.rpow ((params.d : Error) / (params.q : Error)) (1 / (32 : Error)) := by
        exact Real.rpow_nonneg (d_q_ratio_nonneg params) _
      nlinarith
    have herror_ge_one : 1 ≤ selfImprovementError params eps delta := by
      rw [selfImprovementError_eq_finalStagePowerSum]
      nlinarith [one_le_m_cast params, hsum_ge_one]
    exact selfImprovement_of_error_ge_one
      params strategy eps delta gamma nu hgood G herror_ge_one hnu_nonneg

/-- Self-improvement only uses the axis-parallel and point self-consistency
parts of the good-strategy hypothesis.

Paper origin: `references/ldt-paper/self_improvement.tex:24-60` and
`references/ldt-paper/self_improvement.tex:631-811`.

The displayed Section 9 construction is written in terms of the point
measurement \(A^u\), the input polynomial measurement \(G\), and the scalar
bounds `eps` and `delta`; the diagonal-line error parameter `gamma` is part of
the paper's standing good-strategy context but does not occur in
`selfImprovementError` or in `SelfImprovementConclusion`.  This wrapper makes
that independence explicit: it supplies the diagonal component of `IsGood` by
taking the actual diagonal failure as the auxiliary parameter, applies the
source theorem, and then reindexes the conclusion at the caller's `gamma`. -/
theorem selfImprovement_of_axisParallel_selfConsistency
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma nu : Error)
    (haxis : strategy.axisParallelFailureProbability ≤ eps)
    (hself : strategy.selfConsistencyFailureProbability ≤ delta)
    (G : Measurement (Polynomial params) ι)
    (hcons : ConsRel strategy.state (uniformDistribution (Point params))
      (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
      (polynomialEvaluationFamily params G.toSubMeas) nu) :
    ∃ H : ProjSubMeas (Polynomial params) ι, ∃ Z : MIPStarRE.Quantum.Op ι,
      SelfImprovementConclusion params strategy G H Z eps delta gamma nu := by
  let gamma₀ : Error := strategy.diagonalFailureProbability
  have hgood₀ : strategy.IsGood eps delta gamma₀ :=
    { axisParallelTest := haxis
      selfConsistencyTest := hself
      diagonalLineTest := le_rfl }
  rcases selfImprovement params strategy eps delta gamma₀ nu hgood₀ G hcons with
    ⟨H, Z, hHZ⟩
  exact ⟨H, Z,
    { completeness := hHZ.completeness
      pointConsistency := hHZ.pointConsistency
      selfCloseness := hHZ.selfCloseness
      positiveSemidefiniteWitness := hHZ.positiveSemidefiniteWitness
      dualDominatesAveragedPoint := hHZ.dualDominatesAveragedPoint
      projectiveResidualBound := hHZ.projectiveResidualBound }⟩

end MIPStarRE.LDT.SelfImprovement
