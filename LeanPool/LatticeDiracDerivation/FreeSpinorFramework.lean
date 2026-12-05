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

public import LeanPool.LatticeDiracDerivation.CompleteFreeFermion

/-!
# Free-spinor framework lock

The free-spinor chain is a theorem-only continuation of the free-fermion
result. No native dynamics are changed.
-/

@[expose] public section


namespace LeanDirac

/--
Certificate collecting the four-component free-spinor framework inherited from the
cubical derivation.
-/
structure FreeSpinorFrameworkCertificate : Prop where
  prior : CompleteFreeFermionCertificate
  framework : FreeFermionFrameworkCertificate
  nativeMass : chi0 = 19

theorem free_spinor_framework_lock : FreeSpinorFrameworkCertificate where
  prior := complete_free_fermion
  framework := free_fermion_framework_lock
  nativeMass := free_fermion_native_rest_mass_is_nineteen

end LeanDirac
