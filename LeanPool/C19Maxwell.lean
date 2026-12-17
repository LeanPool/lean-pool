/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/



/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19Maxwell.Maxwell
public import LeanPool.C19Maxwell.Radiation

/-!
# Polarized vacuum Maxwell waves and their energy and momentum on C19

Source: url:https://github.com/gpartin/LeanMaxwellDerivation/tree/8ba1c40fa36fa88d01a8c658680f2f33d920c64f
Authors: G. D. Partin
Status: verified
Main declarations: `LeanEinstein.Stage2.CorkscrewMaxwell.vacuum_maxwell`,
  `LeanEinstein.Stage2.CorkscrewMaxwell.measured_fields`, `LeanEinstein.Wave.every_wavevector`,
  `LeanEinstein.Wave.directed_transport`, `LeanEinstein.Wave.energy_limit`
Tags: mathematical-physics, maxwell-equations, waves, continuum-limit
MSC: 78A25, 35L05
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
