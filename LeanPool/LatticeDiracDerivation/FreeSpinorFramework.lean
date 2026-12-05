/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.CompleteFreeFermion

/-!
# Free-spinor framework lock

The free-spinor chain is a theorem-only continuation of the free-fermion
result. No native dynamics are changed.
-/

@[expose] public section


namespace LeanDirac

structure FreeSpinorFrameworkCertificate : Prop where
  prior : CompleteFreeFermionCertificate
  framework : FreeFermionFrameworkCertificate
  nativeMass : chi0 = 19

theorem free_spinor_framework_lock : FreeSpinorFrameworkCertificate where
  prior := complete_free_fermion
  framework := free_fermion_framework_lock
  nativeMass := free_fermion_native_rest_mass_is_nineteen

end LeanDirac
