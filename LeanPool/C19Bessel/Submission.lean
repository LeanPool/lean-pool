/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.PreparedJ0Profile
meta import LeanPoolLinters.Challenge

/-! # Challenge for the finite-width cubic Bessel profile -/

challenge_pair

open C19Bessel MeasureTheory Ehrenfest

public theorem problem_prepared_native_ring_J0_profile :
    preparedNativeRingJ0Claim :=
  C19Bessel.prepared_native_ring_J0_profile

public theorem problem_prepared_radial_mass_pos : 0 < preparedRadialMass :=
  C19Bessel.prepared_radial_mass_pos
