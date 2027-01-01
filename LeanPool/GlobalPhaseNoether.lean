/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanNoetherDerivation
at commit 7bdd61caab20f0116fbd420717b50109fb574e58. -/

module

public import LeanPool.GlobalPhaseNoether.NoetherTheorem
public import LeanPool.GlobalPhaseNoether.CanonicalMomentum
public import LeanPool.GlobalPhaseNoether.PhaseCharge
public import LeanPool.GlobalPhaseNoether.PhaseContraction
public import LeanPool.GlobalPhaseNoether.TauCetiComparison

/-!
# Global phase symmetry of a finite lattice Lagrangian

Source: url:https://github.com/gpartin/LeanNoetherDerivation/tree/7bdd61caab20f0116fbd420717b50109fb574e58
Authors: G. D. Partin
Status: verified
Main declarations: `LeanNoether.substrate_potential_phase_contraction_zero`,
  `LeanNoether.substrate_lagrangian_phase_directional_derivative_zero`,
  `LeanNoether.canonical_momentum_is_kinetic_directional_derivative`,
  `LeanNoether.phaseLinkCharge_conserved`, `LeanNoether.TauCetiComparison.native_euler_lagrange`,
  `LeanNoether.TauCetiComparison.native_lagrangianVariation_zero`,
  `LeanNoether.TauCetiComparison.charge_identification`,
  `LeanNoether.TauCetiComparison.native_continuous_phase_charge_conserved`,
  `LeanNoether.TauCetiComparison.uniform_unit_charge`
Tags: symmetry, conservation-law, variational-calculus, lattice-dynamics
MSC: 37J35, 49J40, 70H03
-/

/-! The common phase tangent rotates both complex fields and both velocities.
The potential and Lagrangian first variations vanish along this tangent.
The separate phase tangents yield two canonical time-link charges from the
kinetic momentum of the shared C19 action. The discrete Euler–Lagrange
equation in all state directions preserves both charges. -/

/-
MIT License

Copyright (c) 2026 Greg D. Partin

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
