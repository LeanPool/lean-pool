/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.ScopeAudit

/-!
# Complete free-spinor observable certificate
-/

@[expose] public section


namespace LeanDirac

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
