/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.FreePropagator

/-!
# scope and provenance audit

This certificate keeps the observable package tied to the unchanged
free-fermion chain. The exclusions documented in the claim boundary are
restrictions, not propositions manufactured inside Lean.
-/

@[expose] public section


namespace LeanDirac

structure ScopeAuditCertificate : Prop where
  unchangedFramework : FreeSpinorFrameworkCertificate
  inheritedFreeTheory : CompleteFreeFermionCertificate
  basis : SpinorBasisCertificate
  branches : FreeSpinorProjectedSpinorCertificate
  nativeMassOnly : chi0 = 19

theorem free_spinor_scope_audit : ScopeAuditCertificate where
  unchangedFramework := free_spinor_framework_lock
  inheritedFreeTheory := complete_free_fermion
  basis := free_spinor_spinor_basis
  branches := free_spinor_projected_spinors
  nativeMassOnly := free_fermion_native_rest_mass_is_nineteen

end LeanDirac
