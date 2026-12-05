/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.CompleteDiracDerivation

/-!
# Free linearized Dirac sector from a reciprocal C19 lattice action

Source: url:https://github.com/gpartin/LeanDiracDerivation/tree/b4522cd1d78dd52075ac7b245f3cbd9ae7126c82
Authors: G. D. Partin
Status: verified
Main declarations: `LeanDirac.complete_dirac_derivation`,
  `LeanDirac.substrate_action_mode_to_free_dirac`, `LeanDirac.substrate_action`,
  `LeanDirac.substrate_action_variation`, `LeanDirac.substrate_transverse_action_compatibility`,
  `LeanDirac.cubical_vector_bivector_isometry`, `LeanDirac.cubical_flavor_classification`,
  `LeanDirac.lorentz_spin_half_from_native_action`, `LeanDirac.complete_covariant_observables`,
  `LeanDirac.covariant_observable_fierz_completeness`,
  `LeanDirac.covariant_observable_on_shell_pauli_lubanski_spin_half`,
  `LeanDirac.free_fermion_no_global_exact_local_oriented_root`,
  `LeanDirac.free_fermion_absolute_energy_scale_not_selected`
Tags: mathematical-physics, dirac-operator, clifford-algebra, lattice, fourier-analysis
MSC: 81Q05, 15A66, 65M06, 81R20
-/

@[expose] public section
