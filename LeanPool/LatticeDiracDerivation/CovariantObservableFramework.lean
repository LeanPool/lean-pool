/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.CompleteCovariantFreeSpinor

/-!
# framework and gap lock

The covariant-observable result is a theorem-only extension of the
covariant-spinor result.  This certificate deliberately records the inherited
free-sector result before any new notation is added.
-/

@[expose] public section


namespace LeanDirac

structure CovariantObservableFrameworkCertificate : Prop where
  prior : CompleteCovariantFreeSpinorCertificate
  nativeMass : chi0 = 19
  nativeSpeedSquare : c19ContinuumSpeed ^ 2 = 12

theorem covariant_observable_framework_and_gap_lock : CovariantObservableFrameworkCertificate where
  prior := complete_covariant_free_spinor
  nativeMass := free_fermion_native_rest_mass_is_nineteen
  nativeSpeedSquare := c19_continuum_speed_square

end LeanDirac
