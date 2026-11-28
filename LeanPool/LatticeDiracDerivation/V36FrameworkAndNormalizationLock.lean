/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit
ba2cc3616cda93a80fe7140b5ede762bf52567e0.
Upstream source is dual-licensed under MIT or CC0 1.0; used here under MIT.
-/

module

public import LeanPool.LatticeDiracDerivation.V36CubicalVectorBivectorIsometry
public import LeanPool.LatticeDiracDerivation.V32Robustness
public import LeanPool.LatticeDiracDerivation.V35CompleteCovariantObservables

/-!
# V3.6 Stage 2: geometrically normalized action lock

V3.6 changes the live chi kinetic normalization while preserving the action's
two fields, potential, C19 geometry, and reciprocal variational structure.
The live action uses the equal-grade cubical Clifford metric, `B = 1`, hence
`kappa = 19`.  The previous value and the C19-weight value remain explicit
historical controls.
-/

@[expose] public section

namespace LeanDirac.V2

variable {Site : Type}

noncomputable section

/-- Relative chi kinetic weight associated with a proposed `kappa`. -/
def v36BFromKappa (candidateKappa : ℝ) : ℝ := chi0 / candidateKappa

/-- Historical V3.5 value of `kappa`, retained as a control. -/
def v36LegacyKappa : ℝ := 1 / 63
/-- Historical V3.5 relative chi kinetic weight, retained as a control. -/
def v36LegacyB : ℝ := 1197

/-- Candidate obtained if C19 multiplicity is assigned as the chi kinetic
weight.  This is a hypothesis under audit, not a promoted framework value. -/
def v36C19WeightKappa : ℝ := 1
/-- Relative chi kinetic weight for the C19-multiplicity hypothesis. -/
def v36C19WeightB : ℝ := 19

/-- Live V3.6 values obtained from the common Euclidean Clifford metric. -/
def v36EqualMetricKappa : ℝ := 19
/-- Relative chi kinetic weight selected by the common cubical metric. -/
def v36EqualMetricB : ℝ := 1

/-- The reciprocal relation between the candidate normalization parameters. -/
def V36NormalizationRelation (candidateKappa candidateB : ℝ) : Prop :=
  candidateB * candidateKappa = chi0

theorem v36_legacy_pair_exact :
    v36LegacyKappa = 1 / 63 ∧ v36LegacyB = 1197 ∧
      V36NormalizationRelation v36LegacyKappa v36LegacyB := by
  norm_num [v36LegacyKappa, v36LegacyB, V36NormalizationRelation, chi0]

theorem v36_c19_weight_pair_exact :
    v36C19WeightKappa = 1 ∧ v36C19WeightB = 19 ∧
      V36NormalizationRelation v36C19WeightKappa v36C19WeightB := by
  norm_num [v36C19WeightKappa, v36C19WeightB,
    V36NormalizationRelation, chi0]

theorem v36_equal_metric_pair_exact :
    v36EqualMetricKappa = 19 ∧ v36EqualMetricB = 1 ∧
      V36NormalizationRelation v36EqualMetricKappa v36EqualMetricB := by
  norm_num [v36EqualMetricKappa, v36EqualMetricB,
    V36NormalizationRelation, chi0]

theorem v36_live_foundation_is_equal_metric_pair :
    kappa = v36EqualMetricKappa ∧
      chiKineticNormalization = v36EqualMetricB := by
  constructor
  · simpa [v36EqualMetricKappa] using kappa_eq_nineteen
  · simpa [v36EqualMetricB] using chi_kinetic_normalization_eq_one

theorem v36_live_action_is_B_one
    [Fintype Site] (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    v36ResearchC19Lagrangian state velocity geometry =
      c19Lagrangian chi0 1 state velocity geometry :=
  v36_research_c19_lagrangian_uses_equal_grade_kinetic_weight
    state velocity geometry

/-- Certificate locking the V3.6 action normalization and its explicit controls. -/
structure V36FrameworkAndNormalizationLockCertificate : Prop where
  prior : V35CompleteCovariantObservableCertificate
  geometry : V36CubicalVectorBivectorIsometryCertificate
  freeDiracRobustness : V32RobustnessCertificate
  livePair :
    kappa = v36EqualMetricKappa ∧
      chiKineticNormalization = v36EqualMetricB
  liveAction : ∀ {Site : Type} [Fintype Site] (state : State Site)
    (velocity : Velocity Site) (geometry : C19Lattice Site),
    v36ResearchC19Lagrangian state velocity geometry =
      c19Lagrangian chi0 1 state velocity geometry
  legacyRelation : V36NormalizationRelation v36LegacyKappa v36LegacyB
  c19WeightRelation :
    V36NormalizationRelation v36C19WeightKappa v36C19WeightB
  equalMetricRelation :
    V36NormalizationRelation v36EqualMetricKappa v36EqualMetricB

theorem v36_framework_and_normalization_lock :
    V36FrameworkAndNormalizationLockCertificate where
  prior := v35_complete_covariant_observables
  geometry := v36_cubical_vector_bivector_isometry
  freeDiracRobustness := v32_robustness
  livePair := v36_live_foundation_is_equal_metric_pair
  liveAction := v36_live_action_is_B_one
  legacyRelation := v36_legacy_pair_exact.2.2
  c19WeightRelation := v36_c19_weight_pair_exact.2.2
  equalMetricRelation := v36_equal_metric_pair_exact.2.2


end
end LeanDirac.V2
