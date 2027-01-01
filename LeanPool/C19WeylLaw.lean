/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Ported from gpartin/LeanWeylLawDerivation at commit 13063629696e6d0a0c5f9f018037ecb3d1456572.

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

public import LeanPool.C19WeylLaw.OrderedWeyl
public import LeanPool.C19WeylLaw.LatticeEigenmode

/-!
# Ordered spatial Weyl law for the C19 cubic-lattice symbol

Source: url:https://github.com/gpartin/LeanWeylLawDerivation/tree/13063629696e6d0a0c5f9f018037ecb3d1456572
Authors: G. D. Partin
Status: verified
Main declarations: `WeylC19.arbitrarily_large_off_spectrum_radius`,
  `WeylC19.ordered_native_spatial_weyl`
Tags: mathematical-physics, spectral-theory, continuum-limit, lattice
MSC: 35P20, 81Q20
-/
