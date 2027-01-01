/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/


module

public import LeanPool.C19Goldstone.Quartic
public import LeanPool.C19Goldstone.MeasuredScale

/-!
# Classical gapless phase modes of an occupied cubic lattice

Source: url:https://github.com/gpartin/LeanGoldstoneDerivation/tree/e57581e88807c57e4f5d9735671dd72531716955
Authors: G. D. Partin
Status: verified
Main declarations: `C19Goldstone.two_classical_phase_branches`,
  `C19Goldstone.all_real_temporal_roots_unit`, `C19Goldstone.periodic_cycle_cells_diverge`
Tags: mathematical-physics, symmetry, difference-equations, spectral-theory
MSC: 37M05, 39A30, 35Q55
-/

/-! ## Upstream MIT notice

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
