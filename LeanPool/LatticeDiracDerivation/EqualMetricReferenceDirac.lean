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

public import LeanPool.LatticeDiracDerivation.CubicalVectorBivectorIsometry
public import LeanPool.LatticeDiracDerivation.CompleteFreeDirac

/-!
# Equal-metric transverse reference

This module isolates the equal-metric transverse tangent used by the cubical
factorization. The kinetic weight is the geometric value `B = 1` derived in
`Foundation`; no historical normalization candidates enter the statement.
-/

@[expose] public section


namespace LeanDirac

variable {Site : Type} {Edge : Type*}
variable {Mode : Type}

noncomputable section
open Complex Filter Topology

/-- Symmetric second-difference quotient of the auxiliary equal-metric action,
with no free normalization parameter left in the definition. -/
def periodicEqualMetricReferenceTangentQuotient
    {L : ℕ} [NeZero L] {momentum : LatticeMomentum}
    (eps : ℝ) (mode : PeriodicC19FourierMode L momentum)
    (position velocity : UniformCell2) : ℝ :=
  if eps = 0 then
    2 * periodicSiteCount L *
      uniformVacuumModalLagrangian chi0 momentum position velocity
  else
    (equalMetricReferenceC19Lagrangian
        (periodicModeState chi0 eps mode position)
        (periodicModeVelocity eps mode velocity)
        (periodicC19Geometry L) +
      equalMetricReferenceC19Lagrangian
        (periodicModeState chi0 (-eps) mode position)
        (periodicModeVelocity (-eps) mode velocity)
        (periodicC19Geometry L) -
      2 * equalMetricReferenceC19Lagrangian
        (periodicModeState chi0 0 mode position)
        (periodicModeVelocity 0 mode velocity)
        (periodicC19Geometry L)) / eps ^ 2

theorem periodic_equal_metric_reference_tangent_is_c19_tangent
    {L : ℕ} [NeZero L] {momentum : LatticeMomentum}
    (eps : ℝ) (mode : PeriodicC19FourierMode L momentum)
    (position velocity : UniformCell2) :
    periodicEqualMetricReferenceTangentQuotient
        eps mode position velocity =
      periodicC19LagrangianTangentQuotient
        chi0 chiKineticNormalization eps mode position velocity := by
  rfl

/-- Complete action-to-Dirac conclusion for the auxiliary equal-metric tangent. -/
def EqualMetricReferenceModeToFreeDirac : Prop :=
  ∀ {L : ℕ} [NeZero L] (momentum : LatticeMomentum)
    (mode : PeriodicC19FourierMode L momentum)
    (phase : UniformTwoChannelPhase) (direction : UniformCell2)
    (radius : ℝ), 0 ≤ radius →
    (∀ axis, |momentum axis| ≤ radius) →
    2 * radius ≤ 1 →
    Function.Injective (periodicFullNativeTangentEmbed mode) ∧
    periodicNativeTransverseTangentGenerator chi0
        (periodicFullNativeTangentEmbed mode phase) =
      periodicFullNativeTangentEmbed mode
        (uniformVacuumNativeGenerator chi0 momentum phase) ∧
    (∀ candidate : UniformTwoChannelPhase → CubicalCell4,
      (∀ nativePhase,
        cubicalStandardPosition (candidate nativePhase) = nativePhase.1) →
      (∀ nativePhase,
        candidate (uniformTwoChannelKleinGordonVector (chi0 : ℂ)
            (uniformContinuumPx momentum)
            (uniformContinuumPy momentum)
            (uniformContinuumPz momentum) nativePhase) =
          fun component =>
            -I * cubicalStandardHamiltonian (chi0 : ℂ)
              (uniformContinuumPx momentum)
              (uniformContinuumPy momentum)
              (uniformContinuumPz momentum)
              (candidate nativePhase) component) →
      candidate = cubicalPhaseReadout (chi0 : ℂ)
        (uniformContinuumPx momentum)
        (uniformContinuumPy momentum)
        (uniformContinuumPz momentum)) ∧
    (∀ eps longitudinal,
      potentialFirstVariation chi0
        (uniformTransverseState chi0 eps
          (periodicModeField mode (phase.1 0))
          (periodicModeField mode (phase.1 1)))
        (periodicLongitudinalPsiDirection longitudinal)
        (c19Bond (periodicC19Geometry L)) = 0) ∧
    (∀ chiDirection,
      AnalyticHasDerivAt
        (fun eps : ℝ =>
          potentialFirstVariation chi0
            (uniformTransverseState chi0 eps
              (periodicModeField mode (phase.1 0))
              (periodicModeField mode (phase.1 1)))
            (pureChiDirection chiDirection)
            (c19Bond (periodicC19Geometry L))) 0 0) ∧
    periodicTransverseGenerator chi0 (periodicModePhaseEmbed mode phase) =
      periodicModePhaseEmbed mode
        (uniformVacuumNativeGenerator chi0 momentum phase) ∧
    ((∀ (component : Fin 2) (site : PeriodicCubicSite L)
        (testAmplitude : ℂ),
      AnalyticHasDerivAt
        (fun eps : ℝ =>
          potentialFirstVariation chi0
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
          testAmplitude) 0) ∧
      Tendsto
          (fun eps : ℝ =>
            periodicEqualMetricReferenceTangentQuotient
              eps mode phase.1 phase.2)
          (nhds 0)
          (nhds (2 * periodicSiteCount L *
            uniformVacuumModalLagrangian
              chi0 momentum phase.1 phase.2)) ∧
      (uniformCell2RealPair
          (uniformVacuumModalAcceleration chi0 momentum phase.1) direction +
        uniformVacuumModalPotentialVariation
          chi0 momentum phase.1 direction = 0)) ∧
    (uniformVacuumNativeGenerator chi0 momentum phase =
      (fun component =>
        (uniformVacuumContinuumGenerator chi0 momentum phase).1 component +
          (uniformNativeSpatialDefectPhase momentum phase).1 component,
       fun component =>
        (uniformVacuumContinuumGenerator chi0 momentum phase).2 component +
          (uniformNativeSpatialDefectPhase momentum phase).2 component)) ∧
    |c19SpatialRemainder momentum| ≤ 40 * radius ^ 4 ∧
    cubicalCovariantDiracResidual chi0
        (uniformActionToStandardDirac chi0 momentum phase)
        (uniformActionToStandardDirac chi0 momentum
          (uniformVacuumContinuumGenerator chi0 momentum phase))
        (uniformPlaneWaveSpatialDerivative momentum
          (uniformActionToStandardDirac chi0 momentum phase)) =
      fun _ => 0

theorem equal_metric_reference_mode_to_free_dirac :
    EqualMetricReferenceModeToFreeDirac := by
  intro L inst momentum mode phase direction radius hradius hmomentum hsmall
  simpa [periodicEqualMetricReferenceTangentQuotient,
    periodicC19LagrangianTangentQuotient,
    equalMetricReferenceC19Lagrangian] using
    (lfm_periodic_action_mode_to_free_dirac momentum
      chiKineticNormalization mode phase direction radius hradius
      hmomentum hsmall)

end
end LeanDirac
