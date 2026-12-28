/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDarkMatterDerivation at
ff3e89c54ff99c53441060fed1d428f45a967e46 (aligned results),
34b308e4577e994d96ac55c60df7e257d4cfa790 (transverse extension) and
6e72565d5a38cbeaca9dd5982748ff7f70b381cc (compact launch).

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

module

public import LeanPool.C19ClockBias.Inference
public import LeanPool.C19ClockBias.Persistence
public import LeanPool.C19ClockBias.Pulse
public import LeanPool.C19ClockBias.Reconstruction
public import LeanPool.C19ClockBias.TransientResult
public import LeanPool.C19ClockBias.ClockTolerance

/-!
# Material clock reconstruction and opposite inference errors on a C19 lattice

Source: url:https://github.com/gpartin/LeanDarkMatterDerivation/blob/9591a74ea2794bdb80290d8415365b205df63f48/V3/SURPLUS.md
Authors: G. D. Partin
Status: verified
Main declarations: `Dent.Inference.scalar_read`, `Dent.Inference.material_window`,
  `Dent.Inference.scalar_witness`, `Dent.Inference.zero_tail`, `Dent.Dynamic.clocks`,
  `Dent.Dynamic.audit`, `Dent.Dynamic.local_balance`, `Dent.Dynamic.criterion`,
  `Dent.Dynamic.opposite`, `Dent.Dynamic.no_floor`, `Dent.Transient.compact_bias`,
  `Dent.Inference.Timing.opposite`
Tags: mathematical-physics, lattice, difference-equations
MSC: 39A12, 65M06
-/
