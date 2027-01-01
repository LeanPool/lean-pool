/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bell.Comparison
public import LeanPool.C19Bell.MathlibCHSHBridge
public import LeanPool.C19Bell.MathlibJointBridge

/-!
# Bell bounds and singlet correlations from cubical spin readouts

Source: url:https://github.com/gpartin/LeanBellDerivation/tree/57c9e02d3c901facca83d10f27afce79ce1af0aa
Authors: G. D. Partin
Status: verified
Main declarations: `C19Bell.Trial.separated`, `C19Bell.memory_bound`,
  `C19Bell.CommonTurn.invariant_iff`, `C19Bell.CommonTurn.unique_project`, `C19Bell.Origin.verdict`,
  `C19Bell.FixedPair.law`, `C19Bell.FixedPair.ceiling`, `C19Bell.FixedPair.bell`,
  `C19Bell.FixedPair.example_family`, `C19Bell.binary_ensemble_mathlib_bound`,
  `C19Bell.FixedPair.native_joint_CHSHTuple`, `C19Bell.FixedPair.native_expectation_corr`,
  `C19Bell.FixedPair.native_joint_mathlib_score_bound`
Tags: mathematical-physics, spin, bell-inequalities
MSC: 81P45, 81Q05
-/

/-
A single freely evolving C19 history with two unequal launch energies yields a nonzero
alternating two-layer record. The normalized joint spin readout has balanced marginals and
correlation equal to the negative dot product. Its sharp CHSH magnitude is twice the square root
of two. Bounded readings from separated local histories under one common preparation average have
CHSH magnitude at most two. This comparison does not derive separated detector outcomes from
joint weights.
-/

/-
Upstream MIT notice for the Bell proofs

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
