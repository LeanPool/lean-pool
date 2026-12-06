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

public import LeanPool.LatticeDiracDerivation.ScopeAudit

/-!
# Complete free-spinor observable certificate
-/

@[expose] public section


namespace LeanDirac

/--
Certificate combining the projected free spinors, spin sums, helicity, and forward
Gordon identity.
-/
structure CompleteFreeSpinorCertificate : Prop where
  framework : FreeSpinorFrameworkCertificate
  basis : SpinorBasisCertificate
  projectedSpinors : FreeSpinorProjectedSpinorCertificate
  spinSums : FreeSpinorSpinSumCertificate
  observables : FreeSpinorBilinearObservableCertificate
  helicity : HelicityCertificate
  forwardGordon : FreeSpinorForwardGordonCertificate
  freePropagator : FreePropagatorCertificate
  scope : ScopeAuditCertificate

theorem complete_free_spinor : CompleteFreeSpinorCertificate where
  framework := free_spinor_framework_lock
  basis := free_spinor_spinor_basis
  projectedSpinors := free_spinor_projected_spinors
  spinSums := free_spinor_spin_sums
  observables := free_spinor_bilinear_observables
  helicity := free_spinor_helicity
  forwardGordon := free_spinor_forward_gordon
  freePropagator := free_spinor_free_propagator
  scope := free_spinor_scope_audit

end LeanDirac
