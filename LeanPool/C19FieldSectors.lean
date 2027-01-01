/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.SolidBody
public import LeanPool.C19FieldSectors.Stage2.Stencil
public import LeanPool.C19FieldSectors.Stage2.SourceAudit
public import LeanPool.C19FieldSectors.Stage2.ThreeSectors
public import LeanPool.C19FieldSectors.Stage2.MeasuredBalance
public import LeanPool.C19FieldSectors.NewtonShell.Theorem
public import LeanPool.C19FieldSectors.NewtonShell.TauCetiPotential

/-!
# Clock Green function and inverse-distance response on C19

Source: url:https://github.com/gpartin/LeanGravityDerivation/tree/52589ede1eba48c1dfff09ede11b4b1c09073dc7
Authors: G. D. Partin
Status: verified
Main declarations: `LeanEinstein.Stage2.clock_from_measured_energy`,
  `LeanEinstein.Stage2.massive_ball_clock`, `LeanEinstein.Stage2.measuredWeakSourceResponse`,
  `LeanEinstein.Stage2.NewtonShell.newton_shell`,
  `LeanEinstein.Stage2.NewtonShell.native_shell_to_tau_integral`,
  `LeanEinstein.Stage2.NewtonShell.native_tau_shell_regimes`,
  `LeanEinstein.Stage2.NewtonShell.native_ball_to_tau_integral`,
  `LeanEinstein.Stage2.NewtonShell.native_tau_ball_interior`,
  `LeanEinstein.Stage2.NewtonShell.native_tau_ball_center_positive`,
  `LeanEinstein.Stage2.NewtonShell.native_tau_ball_exterior`
Tags: mathematical-physics, discrete-green-function, discrete-laplacian, continuum-limit
MSC: 39A12, 35J08
-/


/-
Upstream license for the imported material

MIT License

Copyright (c) 2026 Greg Partin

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
