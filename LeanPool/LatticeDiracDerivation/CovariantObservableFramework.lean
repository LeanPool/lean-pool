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

public import LeanPool.LatticeDiracDerivation.CompleteCovariantFreeSpinor

/-!
# framework and gap lock

The covariant-observable result is a theorem-only extension of the
covariant-spinor result.  This certificate deliberately records the inherited
free-sector result before any new notation is added.
-/

@[expose] public section


namespace LeanDirac

/--
Certificate collecting the covariant spinor and finite Lorentz foundations used by
the observable chain.
-/
structure CovariantObservableFrameworkCertificate : Prop where
  prior : CompleteCovariantFreeSpinorCertificate
  nativeMass : chi0 = 19
  nativeSpeedSquare : c19ContinuumSpeed ^ 2 = 12

theorem covariant_observable_framework_and_gap_lock : CovariantObservableFrameworkCertificate where
  prior := complete_covariant_free_spinor
  nativeMass := free_fermion_native_rest_mass_is_nineteen
  nativeSpeedSquare := c19_continuum_speed_square

end LeanDirac
