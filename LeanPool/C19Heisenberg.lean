/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Heisenberg.Spin
public import LeanPool.C19Heisenberg.TauCetiComparison

/-!
# Sharp long-wave uncertainty on the C19 lattice

Source: url:https://github.com/gpartin/leanheisenbergderivation/tree/9bdcee18bf3d11e533caaf3e474da397fd340e1f
Authors: G. D. Partin
Status: verified
Main declarations: `C19Heisenberg.unique_gain`, `C19Heisenberg.four_component`,
  `C19Heisenberg.optimal`, `C19Heisenberg.dirac_sharp`,
  `C19Heisenberg.TauCetiComparison.compressed_formalAdjoint`,
  `C19Heisenberg.TauCetiComparison.composed_image`,
  `C19Heisenberg.TauCetiComparison.commutator_expectation`,
  `C19Heisenberg.TauCetiComparison.centered_commutator_from_products`,
  `C19Heisenberg.TauCetiComparison.robertson_schrodinger`,
  `C19Heisenberg.TauCetiComparison.nontrivial_witness`
Tags: mathematical-physics, uncertainty-principle, lattice-waves
MSC: 81P15, 39A14
-/

/-
Upstream license for the imported material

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
