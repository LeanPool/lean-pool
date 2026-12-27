/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerAlgorithm
public import LeanPool.LayerRelations.WidthTheorems
public import LeanPool.LayerRelations.PermGrowth

/-!
# Periods of coded blocks and exact-length state relations

Source: url:https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/f8373ce5d03797aa3504b903ff6aa6bb87b5d551/results/layer-solver
Authors: Ranbaixin
Status: verified
Main declarations: `NP13.classify`, `NP13.exact_permutation`, `NP13.Paper.original`,
  `NP13.measure_spec`, `NP13.analyse`, `NP13.query_bound`, `NP13.at_certificate_iff`,
  `ExactWidth.uniform_shift`, `ExactWidth.onset_bound`, `ExactWidth.tight`,
  `ExactWidth.cyclic_test`, `ExactWidth.period_120`, `NP13.weight_dilate`, `NP13.weight_of_blocks`,
  `NP13.subexponential`, `NP13.layer_subexp_of_blocks`, `NP13.permuted_period`,
  `NP13.permuted_bound`, `NP13.permuted_subexponential`
Tags: automata-theory, uniform-substitutions, combinatorics-on-words, periodicity, state-equivalence
MSC: 68R15, 68Q45, 05C20
-/

/-
The cited solver uses the earlier classification of coded block relations.
For a finite ordered input alphabet, the transition row of a state can be
read as a substitution word. Comparing all words of one length then compares
the coded blocks at that level. The additional edge hypotheses give a sharper
onset bound. The project card links each result to its source.
-/

/-
MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
