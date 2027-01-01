/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Measured
public import LeanPool.C19Pauli.TauCetiComparison
public import LeanPool.C19Pauli.MathlibHilbertComparison

/-!
# Sharp spin uncertainty for cubical Dirac packets

Source: url:https://github.com/gpartin/LeanPauliDerivation/tree/3ccb929513f32d5f95e7b36a1084a7e864e8f8f4
Authors: G. D. Partin
Status: verified
Main declarations: `C19Pauli.optimal_factor`, `C19Pauli.corner_action`, `C19Pauli.action_gap`,
  `C19Pauli.action_uncertainty`, `C19Pauli.corner_sum`, `C19Pauli.action_sharp`,
  `C19Pauli.TauCetiComparison.generator_eq`, `C19Pauli.TauCetiComparison.both_native_blocks`,
  `C19Pauli.TauCetiComparison.native_product`, `C19Pauli.TauCetiComparison.native_commutator`,
  `C19Pauli.TauCetiComparison.native_determinant`, `C19Pauli.TauCetiComparison.native_range`,
  `C19Pauli.TauCetiComparison.both_native_projections`,
  `C19Pauli.TauCetiComparison.projected_weight`, `C19Pauli.TauCetiComparison.crossed_axis_witness`,
  `C19Pauli.MathlibHilbertComparison.independent_pauli_adjoint`,
  `C19Pauli.MathlibHilbertComparison.both_hilbert_blocks`,
  `C19Pauli.MathlibHilbertComparison.both_hilbert_projections`,
  `C19Pauli.MathlibHilbertComparison.hilbert_operator_weights`,
  `C19Pauli.MathlibHilbertComparison.hilbert_complementary_pair`,
  `C19Pauli.MathlibHilbertComparison.hilbert_nonzero_projection_witness`
Tags: mathematical-physics, uncertainty-principle, spin
MSC: 81P15, 81R05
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
