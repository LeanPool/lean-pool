/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanKleinGordonDerivation at commit
267aa174933cae6ddf1f7807a5198a5a318d8572.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon014EvolutionConvergence

/-!
# General smooth-reference convergence for a C19 Klein-Gordon lattice

Source: url:https://github.com/gpartin/LeanKleinGordonDerivation/tree/267aa174933cae6ddf1f7807a5198a5a318d8572
Authors: G. D. Partin
Status: verified
Main declarations: `KleinGordonFormal.v405_yields_klein_gordon_and_schrodinger`,
  `KleinGordonFormal.c19_hessian_isotropy`,
  `KleinGordonFormal.smooth_standard_KG_native_evolution_bound`,
  `KleinGordonFormal.smooth_standard_KG_family_converges`
Tags: mathematical-physics, Klein-Gordon-equation, Schrodinger-equation,
  finite-difference-methods, lattice
MSC: 35L05, 35Q40, 65M12, 81T25

The formalization starts from a declared reciprocal two-field C19 lattice
action, derives a selected scalar tangent, and proves its finite-mode
Klein-Gordon and low-momentum Schrodinger readouts. Its main new result is an
explicit finite-time stability-consistency theorem for exact native scalar
evolution near arbitrary smooth, non-plane-wave Klein-Gordon references.

The convergence theorem assumes vanishing time step, initial phase mismatch,
and uniform fourth-directional long-wave defect. It proves sitewise convergence
of position and staggered velocity on fixed finite horizons, with error bounded
by `exp (458 * T) * (E0 + T * (Mt * dt^2 / 12 + 2 * Ms))`. It is not a theorem
for arbitrary lattice data, the full nonlinear two-field action, or a
fixed-physical-scale spatial interpolation limit.
-/

@[expose] public section
