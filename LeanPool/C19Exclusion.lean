/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Pairs
public import LeanPool.C19Exclusion.TauCetiBridge

/-!
# Pauli exclusion algebra from cubical Dirac modes

Source: url:https://github.com/gpartin/LeanBellDerivation/tree/0606079da15cc55592ba8c1b716698874ca17c94
Authors: G. D. Partin
Status: verified
Main declarations: `C19Bell.CornerPair.exchange`, `C19Bell.CornerPair.bonds`,
  `C19Bell.CornerPair.full_sector`, `C19Bell.CornerPair.live_record`,
  `C19Bell.DirectExclusion.classification`, `C19Bell.DirectExclusion.comparison`,
  `C19Bell.Creation.no_exclusion`, `C19Bell.CornerPair.no_sum_decision`,
  `C19Bell.TauCetiExclusion.native_pair_iff_full_wedge_nonzero`,
  `C19Bell.TauCetiExclusion.fullGram_eq_det`,
  `C19Bell.TauCetiExclusion.native_pair_zero_iff_fullGram_zero`,
  `C19Bell.TauCetiExclusion.native_record_iff_full_wedge_nonzero`,
  `C19Bell.TauCetiExclusion.explicit_rest_gram_witness`
Tags: mathematical-physics, spin, exterior-algebra
MSC: 81R05, 81Q05
-/

/-
At fixed momentum in either positive-energy Dirac copy, two weighted cubical raises compose to
zero as an operator exactly when the second state lies in the complex span of the nonzero first
state. The opposite spin gives a nonzero operator. An ordered pair of launches realizes one
component as a two-layer field diagnostic. At a positive time step, repeating a nonzero spin
input gives a zero record and a nonzero matter difference from the one-launch control.
No decision using only the history prepared from the summed word can reproduce the test for
all equal-strength inputs. This is an algebraic exclusion criterion with explicit limits on
occupation interpretations.
-/

/-
Upstream MIT notice for the exclusion proofs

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
