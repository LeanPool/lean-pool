/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Liouville.Consequences
public import LeanPool.C19Liouville.Staggered
public import LeanPool.C19Liouville.Symplectic
public import LeanPool.C19Liouville.MathlibSymplectic

/-!
# Finite C19 phase-space volume and symplectic preservation

Source: url:https://github.com/gpartin/LeanLiouvilleDerivation/tree/f7c5745723feca9beef2bed66501a03dfef7900a
Authors: G. D. Partin
Status: verified
Main declarations: `Liouville.native_step_conjugacy`, `Liouville.nativePairStep_measurePreserving`,
  `Liouville.c19_pair_volume`, `Liouville.c19_iterate_volume`,
  `Liouville.nativeStaggeredStep_measurePreserving`, `Liouville.pairToStaggered_staggeredToPair`,
  `Liouville.coordAcceleration_eq_neg_nativeGradient`, `Liouville.nativePairStep_symplectic`,
  `Liouville.nativePairStep_iterate_symplectic`, `Liouville.c19_pair_symplectic`,
  `Liouville.c19_iterate_symplectic`, `Liouville.phaseRead_eq_imp_eq`,
  `Liouville.phaseRead_symplectic_form`, `Liouville.phaseJacobian_mem_symplecticGroup`,
  `Liouville.phaseJacobian_det_eq_one`
Tags: mathematical-physics, dynamical-systems, measure-preservation, symplectic-geometry
MSC: 37M25, 70H15
-/

/-
Upstream MIT notice for the Liouville proofs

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
