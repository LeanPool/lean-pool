/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.SubstrateActionFreeDirac
public import LeanPool.LatticeDiracDerivation.CompleteCovariantObservables

/-!
# Complete Dirac derivation

This certificate packages the single production proof chain from the
substrate action and its derived first variation to the free transverse
linearized Dirac result and the downstream free-particle consequences.
-/

@[expose] public section


namespace LeanDirac

structure CompleteDiracDerivationCertificate (Site : Type) : Prop where
  action : SubstrateActionCertificate Site
  variation : SubstrateActionVariationCertificate Site
  normalization : CubicalVectorBivectorIsometryCertificate
  exactTransverseRestriction : TransverseActionCompatibilityCertificate Site
  freeDirac : SubstrateActionFreeDiracCertificate Site
  freeConsequences : CompleteCovariantObservablesCertificate
  directActionResult : SubstrateActionModeToFreeDirac

theorem complete_dirac_derivation {Site : Type} :
    CompleteDiracDerivationCertificate Site where
  action := substrate_action
  variation := substrate_action_variation
  normalization := cubical_vector_bivector_isometry
  exactTransverseRestriction := substrate_transverse_action_compatibility
  freeDirac := substrate_action_free_dirac
  freeConsequences := complete_covariant_observables
  directActionResult := substrate_action_mode_to_free_dirac

end LeanDirac
