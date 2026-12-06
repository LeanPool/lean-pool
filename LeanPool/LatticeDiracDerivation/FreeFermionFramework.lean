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

public import LeanPool.LatticeDiracDerivation.LorentzSpin

/-!
# Free-fermion framework and claim lock

This module starts from the sealed free-Dirac and cubical Lorentz/spin
certificates. It adds no field, action term, stencil coefficient, physical
unit, or particle interpretation.
-/

@[expose] public section

namespace LeanDirac

/--
Certificate collecting the action-derived free-fermion framework used by the later
spectral stages.
-/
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
