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

public import LeanPool.KleinGordonDerivation.Core.IndependentTauCetiTarget
public import LeanPool.KleinGordonDerivation.Core.KleinGordon010Certificate
public import LeanPool.KleinGordonDerivation.Core.KleinGordon014EvolutionConvergence
public import LeanPool.KleinGordonDerivation.Core.KleinGordon017Spring
public import LeanPool.KleinGordonDerivation.Core.KleinGordon022Integrated
public import LeanPool.KleinGordonDerivation.Core.KleinGordon023Calibration
public import LeanPool.KleinGordonDerivation.KGBridge
public import LeanPool.KleinGordonDerivation.Localization.C19IntegratedTail

/-!
# C19 Klein-Gordon convergence, nonlinear error bounds and local calibration

Source: url:https://github.com/gpartin/LeanKleinGordonDerivation/tree/a1016a619695604d593f6a50c0c79f40d85bbf77
Authors: G. D. Partin
Status: verified
Main declarations: `KleinGordonFormal.v405_yields_klein_gordon_and_schrodinger`,
  `KleinGordonFormal.smooth_standard_KG_native_evolution_bound`,
  `KleinGordonFormal.smooth_standard_KG_family_converges`, `KleinGordonFormal.Shadow.launch_shadow`,
  `KleinGordonFormal.Integrated.box_obstruction`, `KleinGordonFormal.Calibration.agreement`,
  `KleinGordonFormal.Localization.native_exterior_decay_in_cells`,
  `KleinGordonFormal.Localization.Rotating.harmonic_native_update`,
  `KleinGordonFormal.Localization.Rotating.native_rotating_nonlinear_tail`,
  `KleinGordonFormal.Localization.Rotating.native_rotating_integrated_tail`,
  `KleinGordonFormal.native_sampled_energy_to_independent_target`,
  `KleinGordonFormal.native_kg_solves_independent_laplacian`,
  `KleinGordonFormal.native_rest_envelope_to_independent_phase`,
  `KleinGordonFormal.independent_native_mode_witness`
Tags: mathematical-physics, klein-gordon-equation, schrodinger-equation, finite-differences, lattice
MSC: 35L05, 35Q40, 65M12, 81T25
-/

/-! ## Extension

On the real transverse sector, small two-layer launches admit a finite-time
comparison with the scalar tangent. Two independent observation windows
give matching temporal and spatial estimates in the weak-launch limit.
Volume-weighted convergence tolerates an isolated spike. Alternating
lattice data obstruct convergence to a common sampled reference.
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

/-
MIT License

Copyright (c) 2026 G. D. Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
