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

public import LeanPool.KleinGordonDerivation.Core.KleinGordon010Certificate
public import LeanPool.KleinGordonDerivation.Core.KleinGordon014EvolutionConvergence

/-!
# General smooth-reference convergence for a C19 Klein-Gordon lattice

Source: url:https://github.com/gpartin/LeanKleinGordonDerivation/tree/267aa174933cae6ddf1f7807a5198a5a318d8572
Authors: G. D. Partin
Status: verified
Main declarations: `KleinGordonFormal.v405_yields_klein_gordon_and_schrodinger`,
  `KleinGordonFormal.smooth_standard_KG_native_evolution_bound`,
  `KleinGordonFormal.smooth_standard_KG_family_converges`
Tags: mathematical-physics, klein-gordon-equation, schrodinger-equation, finite-differences, lattice
MSC: 35L05, 35Q40, 65M12, 81T25
-/

/-! ## Evolution estimates

The formalization starts from a declared reciprocal two-field C19 lattice
action and derives a selected scalar tangent with finite-mode Klein-Gordon
and low-momentum Schrodinger readouts.

The reference satisfies the standard Klein-Gordon equation at the lattice
sites and the C19 weighted Hessian identity. Joint spatial `C²` regularity
implies the Hessian identity. For `0 < dt ≤ 1`, the finite-horizon estimate
bounds the uniform phase error by
`exp (458 * T) * (E0 + T * (Mt * dt^2 / 12 + 2 * Ms))`. Here `E0` bounds the
initial phase error and `Mt` and `Ms` bound the fourth derivatives along the
sampled time and positive-bond lines, respectively. The restrictions are
`C⁴` along these lines.

For families with a common `Mt` and fixed finite horizon, the time step,
initial phase error bound, and fourth bond-derivative bound tend to zero.
The position and staggered-velocity errors then tend to zero at every site.
-/

@[expose] public section
