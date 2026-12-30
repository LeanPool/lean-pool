/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.MainInductionStep.Statements
public import LeanPool.AldousLyons.MIPStarRE.LDT.Preliminaries.Defs
public import LeanPool.AldousLyons.MIPStarRE.LDT.Test.StrategyFailures
public import LeanPool.AldousLyons.MIPStarRE.LDT.Commutativity.ScalarApproximation.Core
public import LeanPool.AldousLyons.MIPStarRE.LDT.Pasting.Bernoulli.Final
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.Statements
public import LeanPool.AldousLyons.MIPStarRE.LDT.SelfImprovement.Theorems.Results.SelfImprovementTop.Core

/-!
# Section 6 — Ordinary Self-Improvement Data

Core public API for the ordinary self-improvement data: constructors for
`SelfImprovementData`, the induction-section theorem
`selfImprovementInInductionSection`, the monotone-witness cleanup
`mainInductionOfWitness`, and the source-facing pasting theorem
`ldPastingInInductionSection`.

The answer-valued slice-transport constructors are separated into
`SelfImprovementAssembly.AnswerSlice`.

## References

- `blueprint/src/chapter/ch10_induction.tex`
-/

@[expose] public section

namespace MIPStarRE.LDT.MainInductionStep

open MIPStarRE.LDT
open scoped ComplexOrder MatrixOrder

universe uι

variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

/-- Monotone postprocessing of an explicit witness for the main-induction conclusion.

This helper is the final `error ≤ mainInductionError` cleanup step only; the
actual Section 6 construction is carried by `mainInductionBaseCase`,
`mainInduction`, and their predecessor, self-improvement, and pasting
construction lemmas. -/
theorem mainInductionOfWitness
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma : Error)
    (k : ℕ)
    (hwitness :
      ∃ error : Error, ∃ G : Measurement (Polynomial params) ι,
        ConsRel strategy.state (uniformDistribution (Point params))
          (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
          (polynomialEvaluationFamily params G.toSubMeas)
          error ∧
        error ≤ mainInductionError params k eps delta gamma) :
    ∃ G : Measurement (Polynomial params) ι,
      ConsRel strategy.state (uniformDistribution (Point params))
        (IdxProjMeas.toIdxSubMeas strategy.pointMeasurement)
        (polynomialEvaluationFamily params G.toSubMeas)
        (mainInductionError params k eps delta gamma) := by
  rcases hwitness with ⟨error, G, hG, herror⟩
  refine ⟨G, ?_⟩
  exact ⟨le_trans hG.offDiagonalBound herror⟩

/-- Convert same-register closeness of a projective submeasurement into bipartite strong
self-consistency. -/
private theorem strongSelfConsistency_of_sddRel
    (params : Parameters) [FieldModel params.q] (strategy : SymStrat params ι)
    (eps delta gamma : Error) (H : ProjSubMeas (Polynomial params) ι)
    (hclose : SDDRel strategy.state (uniformDistribution Unit)
        (constSubMeasFamily H.toSubMeas.liftLeft)
        (constSubMeasFamily H.toSubMeas.liftRight)
        (SelfImprovement.selfImprovementError params eps delta)) :
    BipartiteSSCRel strategy.state (uniformDistribution Unit)
      (constSubMeasFamily H.toSubMeas)
      (selfImprovementInInductionError params eps delta gamma) := by
  have hssc_eq :
      bipartiteSSCError strategy.state (uniformDistribution Unit)
          (constSubMeasFamily H.toSubMeas) =
        (1 / 2 : Error) * sddError strategy.state (uniformDistribution Unit)
          (constSubMeasFamily H.toSubMeas.liftLeft)
          (constSubMeasFamily H.toSubMeas.liftRight) := by
    simpa [bipartiteSSCError, sddError, avgOver, uniformDistribution, constSubMeasFamily] using
      Commutativity.qBipartiteSSCDefect_eq_half_qSDD_of_proj
        strategy.state strategy.permInvState H
  refine ⟨hssc_eq ▸ ?_⟩
  have herr_nonneg : 0 ≤ SelfImprovement.selfImprovementError params eps delta :=
    le_trans (sddError_nonneg strategy.state (uniformDistribution Unit)
      (constSubMeasFamily H.toSubMeas.liftLeft)
      (constSubMeasFamily H.toSubMeas.liftRight)) hclose.squaredDistanceBound
  calc
    (1 / 2 : Error) * sddError strategy.state (uniformDistribution Unit)
        (constSubMeasFamily H.toSubMeas.liftLeft)
        (constSubMeasFamily H.toSubMeas.liftRight)
      ≤ (1 / 2 : Error) * SelfImprovement.selfImprovementError params eps delta :=
        mul_le_mul_of_nonneg_left hclose.squaredDistanceBound (by norm_num)
    _ ≤ 1 * SelfImprovement.selfImprovementError params eps delta :=
      mul_le_mul_of_nonneg_right (by norm_num) herr_nonneg
    _ = selfImprovementInInductionError params eps delta gamma := by
      simp [SelfImprovement.selfImprovementError, selfImprovementInInductionError]

/-- Convert the Section 9 self-improvement conclusion into the Section 6
induction-level self-improvement conclusion.

The Section 6 conclusion records the original input submeasurement only as a
parameter; its six mathematical fields concern the output projective
submeasurement and the dual witness.  This lemma isolates that transport, so
the induction-section self-improvement target is not confused with measurement-completion
bookkeeping. -/
theorem selfImprovementInInductionSectionConclusion_ofSelfImprovementConclusion
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params ι)
    (eps delta gamma nu : Error)
    (G : SubMeas (Polynomial params) ι)
    (Gmeas : Measurement (Polynomial params) ι)
    (H : ProjSubMeas (Polynomial params) ι)
    (Z : MIPStarRE.Quantum.Op ι)
    (hfinal :
      SelfImprovement.SelfImprovementConclusion params strategy Gmeas H Z
        eps delta gamma nu) :
    SelfImprovementInInductionSectionConclusion params strategy G H Z
      eps delta gamma nu :=
  { completeness := hfinal.completeness
    pointConsistency := hfinal.pointConsistency
    strongSelfConsistency :=
      strongSelfConsistency_of_sddRel params strategy eps delta gamma H hfinal.selfCloseness
    selfCloseness := hfinal.selfCloseness
    bounded := hfinal.projectiveResidualBound
    dominatesAveragePointOperator := fun h =>
      sub_nonneg.mp (hfinal.dualDominatesAveragedPoint h) }

/-- `thm:self-improvement-in-induction-section`.

Paper origin: `references/ldt-paper/self_improvement.tex:631-811`
(`\label{thm:self-improvement}`), used in the induction section at
`references/ldt-paper/inductive_step.tex:461-485`.  The labelled induction
statement at `references/ldt-paper/inductive_step.tex:249-286` states the input
as a submeasurement, while the proved form at
`references/ldt-paper/self_improvement.tex:635-671` uses a measurement.  This
Lean statement follows the proved measurement-valued form needed in the
induction proof.

The input \(G\) is a complete polynomial measurement, as in the paper's
restated self-improvement theorem.  The conclusion is phrased in the Section 6
record `SelfImprovementInInductionSectionConclusion`, whose fields are exactly
the projective output estimates used in the inductive step.  The proof applies
`SelfImprovement.selfImprovement` and transports the resulting fields into the
Section 6 record. -/
theorem selfImprovementInInductionSection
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
      SelfImprovementInInductionSectionConclusion params strategy G.toSubMeas H Z
        eps delta gamma nu := by
  rcases SelfImprovement.selfImprovement params strategy eps delta gamma nu hgood G hcons with
    ⟨H, Z, hfinal⟩
  exact ⟨H, Z,
    selfImprovementInInductionSectionConclusion_ofSelfImprovementConclusion
      params strategy eps delta gamma nu G.toSubMeas G H Z hfinal⟩

/-- Induction-section self-improvement using only the two strategy bounds
consumed by Section 9.

Paper origin: `references/ldt-paper/self_improvement.tex:631-811`.

This is a formalization-only strengthening of
`selfImprovementInInductionSection`.  The paper states the theorem in the
standing context of an `(eps, delta, gamma)`-good strategy, but the displayed
self-improvement construction uses the axis-parallel and point
self-consistency bounds and its conclusion is independent of the diagonal-line
error parameter. -/
theorem selfImprovementInInductionSection_of_axisParallel_selfConsistency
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
      SelfImprovementInInductionSectionConclusion params strategy G.toSubMeas H Z
        eps delta gamma nu := by
  rcases SelfImprovement.selfImprovement_of_axisParallel_selfConsistency
      params strategy eps delta gamma nu haxis hself G hcons with
    ⟨H, Z, hfinal⟩
  exact ⟨H, Z,
    selfImprovementInInductionSectionConclusion_ofSelfImprovementConclusion
      params strategy eps delta gamma nu G.toSubMeas G H Z hfinal⟩

/-- Convert the slice-wise outputs feeding `selfImprovementInInductionSection`
into the bookkeeping object expected by the later inductive step.

Paper origin: `references/ldt-paper/inductive_step.tex:461-551`, using the
self-improvement theorem restated in
`references/ldt-paper/self_improvement.tex:631-811`.

Because `xRestrictedStrategy params strategy x` is only a
`RestrictedSymStrat params ι` rather than a full `SymStrat params ι`, the
restricted-strategy outputs are supplied directly as the six paper-faithful
fields recorded by `SelfImprovementData`. -/
noncomputable def SelfImprovementData.ofSelfImprovementInInductionSection
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma : Error)
    (k : ℕ)
    (restrictionPkg : SliceRestrictionData params strategy eps delta gamma)
    (inductionPkg : PerSliceInductionData params strategy eps delta gamma restrictionPkg k)
    (hslice :
      ∀ x,
        ∃ H : ProjSubMeas (Polynomial params) ι, ∃ Z : MIPStarRE.Quantum.Op ι,
          CompletenessAtLeast strategy.state H.toSubMeas.liftLeft
            ((1 - inductionPkg.sliceError x) -
              sliceSelfImprovementError params restrictionPkg x) ∧
          ConsRel strategy.state (uniformDistribution (Point params))
            (IdxProjMeas.toIdxSubMeas (xRestrictedStrategy params strategy x).pointMeasurement)
            (polynomialEvaluationFamily params H.toSubMeas)
            (sliceSelfImprovementError params restrictionPkg x) ∧
          BipartiteSSCRel strategy.state (uniformDistribution Unit)
            (constSubMeasFamily H.toSubMeas)
            (sliceSelfImprovementError params restrictionPkg x) ∧
          SDDRel strategy.state (uniformDistribution Unit)
            (constSubMeasFamily (leftPlacedSubMeas (ιB := ι) H.toSubMeas))
            (constSubMeasFamily (rightPlacedSubMeas (ιA := ι) H.toSubMeas))
            (sliceSelfImprovementError params restrictionPkg x) ∧
          tensorFailureExpectation strategy.state Z H.toSubMeas ≤
            sliceSelfImprovementError params restrictionPkg x ∧
          (∀ h : Polynomial params,
            IdxPolyFamily.averagedSlicePointEvaluationOperator strategy x h ≤ Z)) :
    SelfImprovementData params strategy eps delta gamma k restrictionPkg inductionPkg := by
  classical
  let sliceProj : Fq params → ProjSubMeas (Polynomial params) ι :=
    fun x => Classical.choose (hslice x)
  let sliceWitness : Fq params → MIPStarRE.Quantum.Op ι :=
    fun x => Classical.choose (Classical.choose_spec (hslice x))
  have hslice_props :
      ∀ x,
        CompletenessAtLeast strategy.state (sliceProj x).toSubMeas.liftLeft
          ((1 - inductionPkg.sliceError x) -
            sliceSelfImprovementError params restrictionPkg x) ∧
        ConsRel strategy.state (uniformDistribution (Point params))
          (IdxProjMeas.toIdxSubMeas (xRestrictedStrategy params strategy x).pointMeasurement)
          (polynomialEvaluationFamily params (sliceProj x).toSubMeas)
          (sliceSelfImprovementError params restrictionPkg x) ∧
        BipartiteSSCRel strategy.state (uniformDistribution Unit)
          (constSubMeasFamily (sliceProj x).toSubMeas)
          (sliceSelfImprovementError params restrictionPkg x) ∧
        SDDRel strategy.state (uniformDistribution Unit)
          (constSubMeasFamily (leftPlacedSubMeas (ιB := ι) (sliceProj x).toSubMeas))
          (constSubMeasFamily (rightPlacedSubMeas (ιA := ι) (sliceProj x).toSubMeas))
          (sliceSelfImprovementError params restrictionPkg x) ∧
        tensorFailureExpectation strategy.state (sliceWitness x) (sliceProj x).toSubMeas ≤
          sliceSelfImprovementError params restrictionPkg x ∧
        (∀ h : Polynomial params,
          IdxPolyFamily.averagedSlicePointEvaluationOperator strategy x h ≤ sliceWitness x) := by
    intro x
    simpa [sliceProj, sliceWitness] using
      (Classical.choose_spec (Classical.choose_spec (hslice x)))
  exact
    { sliceProj := sliceProj
      sliceWitness := sliceWitness
      completeness := fun x => (hslice_props x).1
      pointConsistency := fun x => (hslice_props x).2.1
      strongSelfConsistency := fun x => (hslice_props x).2.2.1
      selfCloseness := fun x => (hslice_props x).2.2.2.1
      bounded := fun x => (hslice_props x).2.2.2.2.1
      dominatesAveragePointOperator := fun x h => (hslice_props x).2.2.2.2.2 h }

/-- Narrow transport record for running the Section 9 self-improvement theorem
on each concrete Section 6 slice strategy.

Paper origin: `references/ldt-paper/inductive_step.tex:461-551` and
`references/ldt-paper/self_improvement.tex:631-811`; this records the
formalization boundary needed to run the Section 9 theorem on concrete slice
strategies.

For every slice the record asks for a concrete `SymStrat params ι` whose state,
point-measurement interface, and averaged point operator agree with the
restricted-slice bookkeeping used by Section 6.  The equalities below do not
derive the extra `SymStrat` fields (`permInvState`, `densityFixed`, or
`isNormalized`) from the restricted strategy; those remain part of the supplied
concrete slice strategies.

The Section 9 analytic proof debt is not stored in this record.  The data-record
constructor below calls the paper-facing theorem
`selfImprovementInInductionSection`; its proof applies the Section 9 theorem and
then transports the output estimates to the induction notation. -/
structure SelfImprovementData.SliceStrategyTransport
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma : Error)
    (k : ℕ)
    (restrictionPkg : SliceRestrictionData params strategy eps delta gamma)
    (inductionPkg : PerSliceInductionData params strategy eps delta gamma restrictionPkg k)
    where
  /-- Concrete symmetric strategies realizing the slice interfaces. -/
  sliceStrategy : Fq params → SymStrat params ι
  /-- Each concrete slice strategy uses the ambient state. -/
  state_eq : ∀ x, (sliceStrategy x).state = strategy.state
  /-- Its point measurement agrees with the restricted-slice point interface. -/
  pointMeasurement_eq :
    ∀ x,
      (sliceStrategy x).pointMeasurement =
        (xRestrictedStrategy params strategy x).pointMeasurement
  /-- Its averaged point operator is the averaged slice point operator used by
  Section 6. -/
  averagedPoint_eq :
    ∀ x h,
      IdxPolyFamily.averagedPointEvaluationOperator (sliceStrategy x) h =
        IdxPolyFamily.averagedSlicePointEvaluationOperator strategy x h
  /-- The concrete slice strategy is good with the restricted failure profile. -/
  good :
    ∀ x,
      (sliceStrategy x).IsGood
        (restrictionPkg.profile.axisParallel x)
        (restrictionPkg.profile.selfConsistency x)
        (restrictionPkg.profile.diagonal x)

/-- The averaged slice point-operator compatibility is structural: once a
concrete slice strategy's point measurement agrees with the restricted-slice point
measurement, the averaged point operators agree by unfolding the two averages. -/
theorem SelfImprovementData.SliceStrategyTransport.averagedPoint_eq_of_pointMeasurement_eq
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (sliceStrategy : Fq params → SymStrat params ι)
    (hpoint :
      ∀ x,
        (sliceStrategy x).pointMeasurement =
          (xRestrictedStrategy params strategy x).pointMeasurement) :
    ∀ x h,
      IdxPolyFamily.averagedPointEvaluationOperator (sliceStrategy x) h =
        IdxPolyFamily.averagedSlicePointEvaluationOperator strategy x h := by
  intro x h
  simp [IdxPolyFamily.averagedPointEvaluationOperator,
    IdxPolyFamily.averagedSlicePointEvaluationOperator, hpoint x,
    xRestrictedStrategy_pointMeasurement_apply]

/-- Build `SliceStrategyTransport` without separately assuming averaged point-operator
compatibility.

Paper origin: `references/ldt-paper/inductive_step.tex:461-551`; the averaged
point-operator compatibility is a formal transport between the restricted slice
interface and the Section 9 interface.

The only structural equality needed for that field is `pointMeasurement_eq`.
The remaining inputs are the concrete slice strategies, their state transport, and
their restricted-profile goodness. -/
noncomputable def SelfImprovementData.SliceStrategyTransport.ofPointMeasurementEq
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma : Error)
    (k : ℕ)
    (restrictionPkg : SliceRestrictionData params strategy eps delta gamma)
    (inductionPkg : PerSliceInductionData params strategy eps delta gamma restrictionPkg k)
    (sliceStrategy : Fq params → SymStrat params ι)
    (state_eq : ∀ x, (sliceStrategy x).state = strategy.state)
    (pointMeasurement_eq :
      ∀ x,
        (sliceStrategy x).pointMeasurement =
          (xRestrictedStrategy params strategy x).pointMeasurement)
    (good :
      ∀ x,
        (sliceStrategy x).IsGood
          (restrictionPkg.profile.axisParallel x)
          (restrictionPkg.profile.selfConsistency x)
          (restrictionPkg.profile.diagonal x)) :
    SelfImprovementData.SliceStrategyTransport params strategy eps delta gamma k
      restrictionPkg inductionPkg where
  sliceStrategy := sliceStrategy
  state_eq := state_eq
  pointMeasurement_eq := pointMeasurement_eq
  averagedPoint_eq :=
    SelfImprovementData.SliceStrategyTransport.averagedPoint_eq_of_pointMeasurement_eq
      params strategy sliceStrategy pointMeasurement_eq
  good := good

/-- Transport restricted-slice goodness to a concrete slice strategy once the
state and the measurements used by the three LDT subtests agree with
`xRestrictedStrategy`.

This is a structural helper for the successor route: it uses the
`restrictedGood` field already stored in `SliceRestrictionData.profile` and
does not introduce additional Section 9 analytic assumptions. -/
theorem SelfImprovementData.SliceStrategyTransport.good_of_restrictedGood
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma : Error)
    (restrictionPkg : SliceRestrictionData params strategy eps delta gamma)
    (sliceStrategy : Fq params → SymStrat params ι)
    (state_eq : ∀ x, (sliceStrategy x).state = strategy.state)
    (pointMeasurement_eq :
      ∀ x,
        (sliceStrategy x).pointMeasurement =
          (xRestrictedStrategy params strategy x).pointMeasurement)
    (axisParallelMeasurement_eq :
      ∀ x,
        (sliceStrategy x).axisParallelMeasurement.toIdxProjMeas =
          (xRestrictedStrategy params strategy x).axisParallelMeasurement.toIdxProjMeas)
    (diagonalMeasurement_eq :
      ∀ x,
        (sliceStrategy x).diagonalMeasurement.toIdxProjMeas =
          (xRestrictedStrategy params strategy x).diagonalMeasurement) :
    ∀ x,
      (sliceStrategy x).IsGood
        (restrictionPkg.profile.axisParallel x)
        (restrictionPkg.profile.selfConsistency x)
        (restrictionPkg.profile.diagonal x) := by
  intro x
  have hgood := restrictionPkg.profile.restrictedGood x
  refine ⟨?_, ?_, ?_⟩
  · have hfail : (sliceStrategy x).axisParallelFailureProbability =
        (xRestrictedStrategy params strategy x).axisParallelFailureProbability := by
      unfold SymStrat.axisParallelFailureProbability
        RestrictedSymStrat.axisParallelFailureProbability
        axisParallelPointAnswerFamily RestrictedSymStrat.axisParallelPointAnswerFamily
        axisParallelLineAnswerFamily RestrictedSymStrat.axisParallelLineAnswerFamily
      simp [state_eq x, pointMeasurement_eq x, axisParallelMeasurement_eq x]
    simpa [hfail] using hgood.axisParallelTest
  · have hfail : (sliceStrategy x).selfConsistencyFailureProbability =
        (xRestrictedStrategy params strategy x).selfConsistencyFailureProbability := by
      unfold SymStrat.selfConsistencyFailureProbability
        RestrictedSymStrat.selfConsistencyFailureProbability
      simp [state_eq x, pointMeasurement_eq x]
    simpa [hfail] using hgood.selfConsistencyTest
  · have hfail : (sliceStrategy x).diagonalFailureProbability =
        (xRestrictedStrategy params strategy x).diagonalFailureProbability := by
      unfold SymStrat.diagonalFailureProbability
        RestrictedSymStrat.diagonalFailureProbability
        diagonalPointAnswerFamily RestrictedSymStrat.restrictedDiagonalPointAnswerFamily
        diagonalLineAnswerFamily RestrictedSymStrat.restrictedDiagonalLineAnswerFamily
      simp [state_eq x, pointMeasurement_eq x, diagonalMeasurement_eq x]
    simpa [hfail] using hgood.diagonalLineTest

/-- Build `SliceStrategyTransport` from concrete slice strategies and measurement
transport.

Paper origin: `references/ldt-paper/inductive_step.tex:461-551` and
`references/ldt-paper/self_improvement.tex:631-811`.

This constructor fills both structural fields that are forced by the restricted
slice interface: `averagedPoint_eq` follows from point-measurement transport and
`good` follows from the restricted failure profile plus state/axis/diagonal
measurement transport.  The remaining non-structural inputs are the concrete
slice strategies themselves. -/
noncomputable def SelfImprovementData.SliceStrategyTransport.ofMeasurementEq
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma : Error)
    (k : ℕ)
    (restrictionPkg : SliceRestrictionData params strategy eps delta gamma)
    (inductionPkg : PerSliceInductionData params strategy eps delta gamma restrictionPkg k)
    (sliceStrategy : Fq params → SymStrat params ι)
    (state_eq : ∀ x, (sliceStrategy x).state = strategy.state)
    (pointMeasurement_eq :
      ∀ x,
        (sliceStrategy x).pointMeasurement =
          (xRestrictedStrategy params strategy x).pointMeasurement)
    (axisParallelMeasurement_eq :
      ∀ x,
        (sliceStrategy x).axisParallelMeasurement.toIdxProjMeas =
          (xRestrictedStrategy params strategy x).axisParallelMeasurement.toIdxProjMeas)
    (diagonalMeasurement_eq :
      ∀ x,
        (sliceStrategy x).diagonalMeasurement.toIdxProjMeas =
          (xRestrictedStrategy params strategy x).diagonalMeasurement) :
    SelfImprovementData.SliceStrategyTransport params strategy eps delta gamma k
      restrictionPkg inductionPkg :=
  SelfImprovementData.SliceStrategyTransport.ofPointMeasurementEq
    params strategy eps delta gamma k restrictionPkg inductionPkg sliceStrategy state_eq
    pointMeasurement_eq
    (SelfImprovementData.SliceStrategyTransport.good_of_restrictedGood
      params strategy eps delta gamma restrictionPkg sliceStrategy state_eq
      pointMeasurement_eq axisParallelMeasurement_eq diagonalMeasurement_eq)

/-- Concrete slice strategies give the slice-wise Section 9 outputs used by the
ordinary self-improvement data in the successor step.

Paper origin: `references/ldt-paper/inductive_step.tex:461-551` and
`references/ldt-paper/self_improvement.tex:631-811`.

This is an internal transport theorem.  It applies
`selfImprovementInInductionSection` to each ordinary slice strategy supplied by
`SliceStrategyTransport`, and then rewrites the state, point-measurement, and
averaged-point conclusions back into the restricted-slice notation used in the
successor step. -/
theorem SelfImprovementData.slice_outputs_ofSliceStrategyTransport
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma : Error)
    (k : ℕ)
    (restrictionPkg : SliceRestrictionData params strategy eps delta gamma)
    (inductionPkg : PerSliceInductionData params strategy eps delta gamma restrictionPkg k)
    (sliceTransport :
      SelfImprovementData.SliceStrategyTransport params strategy eps delta gamma k
        restrictionPkg inductionPkg) :
    ∀ x,
      ∃ H : ProjSubMeas (Polynomial params) ι, ∃ Z : MIPStarRE.Quantum.Op ι,
        CompletenessAtLeast strategy.state H.toSubMeas.liftLeft
          ((1 - inductionPkg.sliceError x) -
            sliceSelfImprovementError params restrictionPkg x) ∧
        ConsRel strategy.state (uniformDistribution (Point params))
          (IdxProjMeas.toIdxSubMeas (xRestrictedStrategy params strategy x).pointMeasurement)
          (polynomialEvaluationFamily params H.toSubMeas)
          (sliceSelfImprovementError params restrictionPkg x) ∧
        BipartiteSSCRel strategy.state (uniformDistribution Unit)
          (constSubMeasFamily H.toSubMeas)
          (sliceSelfImprovementError params restrictionPkg x) ∧
        SDDRel strategy.state (uniformDistribution Unit)
          (constSubMeasFamily (leftPlacedSubMeas (ιB := ι) H.toSubMeas))
          (constSubMeasFamily (rightPlacedSubMeas (ιA := ι) H.toSubMeas))
          (sliceSelfImprovementError params restrictionPkg x) ∧
        tensorFailureExpectation strategy.state Z H.toSubMeas ≤
          sliceSelfImprovementError params restrictionPkg x ∧
        (∀ h : Polynomial params,
          IdxPolyFamily.averagedSlicePointEvaluationOperator strategy x h ≤ Z) := by
  classical
  intro x
  let sliceStrategy := sliceTransport.sliceStrategy x
  have hconsSlice :
      ConsRel sliceStrategy.state (uniformDistribution (Point params))
        (IdxProjMeas.toIdxSubMeas sliceStrategy.pointMeasurement)
        (polynomialEvaluationFamily params (inductionPkg.sliceMeasurement x).toSubMeas)
        (inductionPkg.sliceError x) := by
    have hcons := inductionPkg.pointConsistency x
    rw [← sliceTransport.state_eq x, ← sliceTransport.pointMeasurement_eq x] at hcons
    simpa [sliceStrategy] using hcons
  rcases selfImprovementInInductionSection params
      (sliceTransport.sliceStrategy x)
      (restrictionPkg.profile.axisParallel x)
      (restrictionPkg.profile.selfConsistency x)
      (restrictionPkg.profile.diagonal x)
      (inductionPkg.sliceError x)
      (sliceTransport.good x)
      (inductionPkg.sliceMeasurement x)
      hconsSlice with
    ⟨H, Z, hH⟩
  refine ⟨H, Z, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcomp := hH.completeness
    rw [sliceTransport.state_eq x] at hcomp
    simpa [sliceSelfImprovementError] using hcomp
  · have hpoint := hH.pointConsistency
    rw [sliceTransport.state_eq x, sliceTransport.pointMeasurement_eq x] at hpoint
    simpa [sliceSelfImprovementError] using hpoint
  · have hssc := hH.strongSelfConsistency
    rw [sliceTransport.state_eq x] at hssc
    simpa [sliceSelfImprovementError] using hssc
  · have hclose := hH.selfCloseness
    rw [sliceTransport.state_eq x] at hclose
    simpa [sliceSelfImprovementError] using hclose
  · have hbounded := hH.bounded
    rw [sliceTransport.state_eq x] at hbounded
    simpa [sliceSelfImprovementError] using hbounded
  · intro h
    simpa [sliceTransport.averagedPoint_eq x h] using hH.dominatesAveragePointOperator h

/-- Convert per-slice structural slice data into the Section 6
self-improvement data.

Paper origin: `references/ldt-paper/inductive_step.tex:461-551` and
`references/ldt-paper/self_improvement.tex:631-811`.

The construction assumes the concrete slice strategies and their structural
measurement transports. It applies the theorem
`selfImprovementInInductionSection` slice-by-slice and transports its fields
across the recorded equalities to the restricted-slice interface. -/
noncomputable def SelfImprovementData.ofSliceStrategyTransport
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma : Error)
    (k : ℕ)
    (restrictionPkg : SliceRestrictionData params strategy eps delta gamma)
    (inductionPkg : PerSliceInductionData params strategy eps delta gamma restrictionPkg k)
    (sliceTransport :
      SelfImprovementData.SliceStrategyTransport params strategy eps delta gamma k
        restrictionPkg inductionPkg) :
    SelfImprovementData params strategy eps delta gamma k restrictionPkg inductionPkg := by
  classical
  exact
    SelfImprovementData.ofSelfImprovementInInductionSection
      params strategy eps delta gamma k restrictionPkg inductionPkg
      (SelfImprovementData.slice_outputs_ofSliceStrategyTransport
        params strategy eps delta gamma k restrictionPkg inductionPkg sliceTransport)

/-- Source-facing Lean statement for `thm:ld-pasting-in-induction-section`.

Paper origin: `references/ldt-paper/inductive_step.tex:299-338`
(`\label{thm:ld-pasting-in-induction-section}`).  The statement is the
Chapter 6 restatement of `thm:ld-pasting`, with the error parameters named as
they are used in the main-induction proof.

**Source-faithful transport:** This theorem invokes the unrestricted formal
theorem `Pasting.ldPasting` and projects its point-consistency field into the
induction-section conclusion record.  It carries no additional assumption beyond
the already formalized pasting theorem. -/
theorem ldPastingInInductionSection
    (params : Parameters)
    [FieldModel params.q]
    (strategy : SymStrat params.next ι)
    (eps delta gamma kappa zeta : Error)
    (hgood : strategy.IsGood eps delta gamma)
    (family : IdxPolyFamily params ι)
    (hcomplete : family.Complete strategy.state kappa)
    (hcons : family.ConsistentWithPoints strategy zeta)
    (hself : family.StronglySelfConsistent strategy.state zeta)
    (hbound : IdxPolyFamily.SliceBoundednessInput strategy family zeta)
    (k : ℕ)
    (hk : 400 * params.m * params.d ≤ k) :
    ∃ H : Measurement (Polynomial params.next) ι,
      LdPastingInInductionSectionConclusion params strategy family H
        eps delta gamma kappa zeta k := by
  obtain ⟨H, hH⟩ :=
    Pasting.ldPasting params strategy eps delta gamma kappa zeta
      hgood family hcomplete hcons hself hbound k hk
  refine ⟨H, ?_⟩
  exact ⟨hH.pointConsistency⟩


end MIPStarRE.LDT.MainInductionStep
