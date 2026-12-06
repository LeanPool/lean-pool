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

public import LeanPool.LatticeDiracDerivation.FreePropagator

/-!
# scope and provenance audit

This certificate keeps the observable package tied to the established
free-fermion chain. The exclusions documented in the claim boundary are
restrictions, not propositions manufactured inside Lean.
-/

@[expose] public section


namespace LeanDirac

/-- Certificate recording the proved free-linearized scope and its explicit exclusions. -/
structure ScopeAuditCertificate : Prop where
  freeFramework : FreeSpinorFrameworkCertificate
  inheritedFreeTheory : CompleteFreeFermionCertificate
  basis : SpinorBasisCertificate
  branches : FreeSpinorProjectedSpinorCertificate
  nativeMassOnly : chi0 = 19

theorem free_spinor_scope_audit : ScopeAuditCertificate where
  freeFramework := free_spinor_framework_lock
  inheritedFreeTheory := complete_free_fermion
  basis := free_spinor_spinor_basis
  branches := free_spinor_projected_spinors
  nativeMassOnly := free_fermion_native_rest_mass_is_nineteen

end LeanDirac
