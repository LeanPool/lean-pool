/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.LorentzSpin

/-!
# Free-fermion framework and claim lock

This module starts from the sealed free-Dirac and cubical Lorentz/spin
certificates. It adds no field, action term, stencil coefficient, physical
unit, or particle interpretation.
-/

@[expose] public section

namespace LeanDirac

structure FreeFermionFrameworkCertificate : Prop where
  freeDirac : CompleteFreeDiracCertificate
  lorentzSpin : LorentzSpinHalfCertificate
  nativeMass :
    (0 : ℝ) ≤ chi0 ∧ chi0 ^ 2 = chi0 ^ 2 ∧
      ∀ mass : ℝ, 0 ≤ mass → mass ^ 2 = chi0 ^ 2 → mass = chi0
  c19Speed : c19ContinuumSpeed ^ 2 = 12
  zeroMode : c19TransportSymbol (fun _ => 0) = 0
  spatialRemainderAtRest : c19SpatialRemainder (fun _ => 0) = 0

theorem free_fermion_framework_lock : FreeFermionFrameworkCertificate where
  freeDirac := complete_first_principles_free_dirac
  lorentzSpin := lorentz_spin_half_from_native_action
  nativeMass := canonical_native_mass_is_chi0
  c19Speed := c19_continuum_speed_square
  zeroMode := c19_transport_symbol_zero
  spatialRemainderAtRest := c19_spatial_remainder_zero_at_origin

end LeanDirac
