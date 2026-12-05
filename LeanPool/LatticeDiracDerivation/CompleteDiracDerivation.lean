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

public import LeanPool.LatticeDiracDerivation.SubstrateActionFreeDirac
public import LeanPool.LatticeDiracDerivation.CompleteCovariantObservables
public import LeanPool.LatticeDiracDerivation.NormalizationClassification

/-!
# Complete Dirac derivation

This certificate packages the single production proof chain from the current
substrate action and its derived first variation to the free transverse
linearized Dirac result and the downstream free-particle consequences.  The
current substrate action extends the retained quartic reference action with a
sixth-power radial well and a direct C19 chi spring.  Their proved equality is
therefore deliberately restricted to the selected uniform-vacuum transverse
family; no equality of the full nonlinear radial dynamics is claimed.
-/

@[expose] public section


namespace LeanDirac

/-- Cumulative certificate for the action-to-free-Dirac proof and its scoped
normalization controls. -/
structure CompleteDiracDerivationCertificate (Site : Type) : Prop where
  action : SubstrateActionCertificate Site
  variation : SubstrateActionVariationCertificate Site
  normalization : CubicalVectorBivectorIsometryCertificate
  /-- The normalization classification component of this certificate. -/
  normalizationClassification : KineticMetricClassificationCertificate
  /-- The reference radial response component of this certificate. -/
  referenceRadialResponse : ReferenceRadialResponseCertificate
  exactTransverseRestriction : TransverseActionCompatibilityCertificate Site
  freeDirac : SubstrateActionFreeDiracCertificate Site
  freeConsequences : CompleteCovariantObservablesCertificate
  directActionResult : SubstrateActionModeToFreeDirac

theorem complete_dirac_derivation {Site : Type} :
    CompleteDiracDerivationCertificate Site where
  action := substrate_action
  variation := substrate_action_variation
  normalization := cubical_vector_bivector_isometry
  normalizationClassification := kinetic_metric_classification
  referenceRadialResponse := reference_radial_response
  exactTransverseRestriction := substrate_transverse_action_compatibility
  freeDirac := substrate_action_free_dirac
  freeConsequences := complete_covariant_observables
  directActionResult := substrate_action_mode_to_free_dirac

end LeanDirac
