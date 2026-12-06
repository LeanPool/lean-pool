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

/-!
# Clock Green function and free waves of a reciprocal cubic lattice action

Source: url:https://github.com/gpartin/LeanEinsteinDerivation/tree/e30a7ca6ec72e5f1f3bb55879993af4def112fe8
Authors: G. D. Partin
Status: verified
Main declarations: `LeanEinstein.Stage2.clock_from_measured_energy`,
  `LeanEinstein.Stage2.massive_ball_clock`, `LeanEinstein.Stage2.CorkscrewMaxwell.vacuum_maxwell`,
  `LeanEinstein.Stage2.CorkscrewMaxwell.measured_fields`,
  `LeanEinstein.Stage2.FreeDiracSector.action_agrees`, `LeanEinstein.Stage2.three_sectors`
Tags: mathematical-physics, discrete-green-function, discrete-laplacian, wave-equation, continuum-limit
MSC: 39A12, 35J08, 78A25
-/

/-!
## Continuum Maxwell measurement

The Maxwell face-difference limits hold at fixed macroscopic phase `kz − √12 kt`.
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
