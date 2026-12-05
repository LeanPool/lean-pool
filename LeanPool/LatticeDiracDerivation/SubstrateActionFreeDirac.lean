/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.TransverseActionCompatibility

/-!
# Free Dirac result from the substrate action

The first variation and tangent quotient are defined from the substrate action
itself. Exact equality on the selected transverse family identifies them with
the already-audited equal-metric tangent expressions. The complete free-Dirac
result is then transported without weakening its conclusion.
-/

@[expose] public section


namespace LeanDirac

variable {Site : Type} {Edge : Type*}
variable {Mode : Type}

noncomputable section
open Complex Filter Topology

/--
Second symmetric difference quotient of the normalized periodic substrate Lagrangian
along a tangent direction.
-/
def periodicNormalizedSubstrateLagrangianTangentQuotient
    {L : Nat} [NeZero L] {momentum : LatticeMomentum}
    (eps : Real) (mode : PeriodicC19FourierMode L momentum)
    (position velocity : UniformCell2) : Real :=
  if eps = 0 then
    2 * periodicSiteCount L *
      uniformVacuumModalLagrangian chi0 momentum position velocity
  else
    (normalizedSubstrateC19Lagrangian
        (periodicModeState chi0 eps mode position)
        (periodicModeVelocity eps mode velocity)
        (periodicC19Geometry L) +
      normalizedSubstrateC19Lagrangian
        (periodicModeState chi0 (-eps) mode position)
        (periodicModeVelocity (-eps) mode velocity)
        (periodicC19Geometry L) -
      2 * normalizedSubstrateC19Lagrangian
        (periodicModeState chi0 0 mode position)
        (periodicModeVelocity 0 mode velocity)
        (periodicC19Geometry L)) / eps ^ 2

theorem periodic_normalized_substrate_tangent_quotient_eq_reference
    {L : Nat} [NeZero L] {momentum : LatticeMomentum}
    (eps : Real) (mode : PeriodicC19FourierMode L momentum)
    (position velocity : UniformCell2) :
    periodicNormalizedSubstrateLagrangianTangentQuotient
        eps mode position velocity =
      periodicEqualMetricReferenceTangentQuotient
        eps mode position velocity := by
  unfold periodicNormalizedSubstrateLagrangianTangentQuotient
    periodicEqualMetricReferenceTangentQuotient
  split
  · rfl
  · rw [periodic_normalized_substrate_lagrangian_eq_reference,
      periodic_normalized_substrate_lagrangian_eq_reference,
      periodic_normalized_substrate_lagrangian_eq_reference]

theorem periodic_normalized_substrate_tangent_tends_to_modal
    {L : Nat} [NeZero L] {momentum : LatticeMomentum}
    (mode : PeriodicC19FourierMode L momentum)
    (position velocity : UniformCell2) :
    Tendsto
      (fun eps : Real =>
        periodicNormalizedSubstrateLagrangianTangentQuotient
          eps mode position velocity)
      (nhds 0)
      (nhds (2 * periodicSiteCount L *
        uniformVacuumModalLagrangian
          chi0 momentum position velocity)) := by
  simp_rw [periodic_normalized_substrate_tangent_quotient_eq_reference]
  rw [show (fun eps : Real =>
      periodicEqualMetricReferenceTangentQuotient
        eps mode position velocity) =
      (fun eps : Real => periodicC19LagrangianTangentQuotient
        chi0 chiKineticNormalization eps mode position velocity) by rfl]
  exact periodic_c19_lagrangian_tangent_tends_to_modal
    chi0 chiKineticNormalization (by norm_num [chi0])
    mode position velocity

/-- The complete action-to-Dirac conclusion with the substrate first variation
and action-defined tangent quotient named directly in the statement. -/
def SubstrateActionModeToFreeDirac : Prop :=
  forall {L : Nat} [NeZero L] (momentum : LatticeMomentum)
    (mode : PeriodicC19FourierMode L momentum)
    (phase : UniformTwoChannelPhase) (direction : UniformCell2)
    (radius : Real), 0 <= radius ->
    (forall axis, |momentum axis| <= radius) ->
    2 * radius <= 1 ->
    Function.Injective (periodicFullNativeTangentEmbed mode) /\
    periodicNativeTransverseTangentGenerator chi0
        (periodicFullNativeTangentEmbed mode phase) =
      periodicFullNativeTangentEmbed mode
        (uniformVacuumNativeGenerator chi0 momentum phase) /\
    (forall candidate : UniformTwoChannelPhase -> CubicalCell4,
      (forall nativePhase,
        cubicalStandardPosition (candidate nativePhase) = nativePhase.1) ->
      (forall nativePhase,
        candidate (uniformTwoChannelKleinGordonVector (chi0 : Complex)
            (uniformContinuumPx momentum)
            (uniformContinuumPy momentum)
            (uniformContinuumPz momentum) nativePhase) =
          fun component =>
            -I * cubicalStandardHamiltonian (chi0 : Complex)
              (uniformContinuumPx momentum)
              (uniformContinuumPy momentum)
              (uniformContinuumPz momentum)
              (candidate nativePhase) component) ->
      candidate = cubicalPhaseReadout (chi0 : Complex)
        (uniformContinuumPx momentum)
        (uniformContinuumPy momentum)
        (uniformContinuumPz momentum)) /\
    (forall eps longitudinal,
      substratePotentialFirstVariation chi0
        (uniformTransverseState chi0 eps
          (periodicModeField mode (phase.1 0))
          (periodicModeField mode (phase.1 1)))
        (periodicLongitudinalPsiDirection longitudinal)
        (c19Bond (periodicC19Geometry L)) = 0) /\
    (forall chiDirection,
      AnalyticHasDerivAt
        (fun eps : Real =>
          substratePotentialFirstVariation chi0
            (uniformTransverseState chi0 eps
              (periodicModeField mode (phase.1 0))
              (periodicModeField mode (phase.1 1)))
            (pureChiDirection chiDirection)
            (c19Bond (periodicC19Geometry L))) 0 0) /\
    periodicTransverseGenerator chi0 (periodicModePhaseEmbed mode phase) =
      periodicModePhaseEmbed mode
        (uniformVacuumNativeGenerator chi0 momentum phase) /\
    ((forall (component : Fin 2) (site : PeriodicCubicSite L)
        (testAmplitude : Complex),
      AnalyticHasDerivAt
        (fun eps : Real =>
          substratePotentialFirstVariation chi0
            (uniformTransverseState chi0 eps
              (periodicModeField mode (phase.1 0))
              (periodicModeField mode (phase.1 1)))
            (periodicTransverseComponentDirection component
              (periodicSingleSiteScalarDirection site testAmplitude))
            (c19Bond (periodicC19Geometry L)))
        (-uniformScalarRealPair
          (periodicModeField mode
            ((uniformVacuumModalAcceleration
              chi0 momentum phase.1) component) site)
          testAmplitude) 0) /\
      Tendsto
          (fun eps : Real =>
            periodicNormalizedSubstrateLagrangianTangentQuotient
              eps mode phase.1 phase.2)
          (nhds 0)
          (nhds (2 * periodicSiteCount L *
            uniformVacuumModalLagrangian
              chi0 momentum phase.1 phase.2)) /\
      (uniformCell2RealPair
          (uniformVacuumModalAcceleration chi0 momentum phase.1) direction +
        uniformVacuumModalPotentialVariation
          chi0 momentum phase.1 direction = 0)) /\
    (uniformVacuumNativeGenerator chi0 momentum phase =
      (fun component =>
        (uniformVacuumContinuumGenerator chi0 momentum phase).1 component +
          (uniformNativeSpatialDefectPhase momentum phase).1 component,
       fun component =>
        (uniformVacuumContinuumGenerator chi0 momentum phase).2 component +
          (uniformNativeSpatialDefectPhase momentum phase).2 component)) /\
    |c19SpatialRemainder momentum| <= 40 * radius ^ 4 /\
    cubicalCovariantDiracResidual chi0
        (uniformActionToStandardDirac chi0 momentum phase)
        (uniformActionToStandardDirac chi0 momentum
          (uniformVacuumContinuumGenerator chi0 momentum phase))
        (uniformPlaneWaveSpatialDerivative momentum
          (uniformActionToStandardDirac chi0 momentum phase)) =
      fun _ => 0

theorem substrate_action_mode_to_free_dirac :
    SubstrateActionModeToFreeDirac := by
  intro L inst momentum mode phase direction radius hradius hmomentum hsmall
  simpa only [
    substrate_uniform_transverse_potential_first_variation_eq_reference,
    periodic_normalized_substrate_tangent_quotient_eq_reference] using
    (equal_metric_reference_mode_to_free_dirac momentum mode phase direction
      radius hradius hmomentum hsmall)

/--
Certificate connecting the normalized substrate-action Hessian to the scoped free
Dirac factorization.
-/
structure SubstrateActionFreeDiracCertificate (Site : Type) : Prop where
  action : SubstrateActionCertificate Site
  variation : SubstrateActionVariationCertificate Site
  normalization : CubicalVectorBivectorIsometryCertificate
  transverseCompatibility : TransverseActionCompatibilityCertificate Site
  actionToFreeDirac : SubstrateActionModeToFreeDirac

theorem substrate_action_free_dirac : SubstrateActionFreeDiracCertificate Site where
  action := substrate_action
  variation := substrate_action_variation
  normalization := cubical_vector_bivector_isometry
  transverseCompatibility := substrate_transverse_action_compatibility
  actionToFreeDirac := substrate_action_mode_to_free_dirac

end
end LeanDirac
