/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.Precise
public import LeanPool.DBonacciShifts.ProbeCount
public import LeanPool.DBonacciShifts.SmallExact
public import LeanPool.DBonacciShifts.Weight

/-!
# State bounds and distinguishing suffixes for shifted d-bonacci words

Source: url:https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/9ea6455fc12758402cbd674c97f15051b246ad48/results/phase-probes
Authors: Ranbaixin
Status: verified
Main declarations: `Multinacci.logarithmic`, `Multinacci.lower`, `Multinacci.fibonacci`,
  `Multinacci.CanonicalPoint.complete`, `Multinacci.CanonicalPoint.same_budget`,
  `Multinacci.CanonicalPoint.full_bound`, `Multinacci.CanonicalPoint.inclusive`,
  `Multinacci.Probes.one_probe`, `Multinacci.Probes.unique_small`, `Multinacci.Probes.exactly_two`,
  `Multinacci.Probes.width`, `Multinacci.Late.cutoff`, `Multinacci.Late.precise`,
  `Multinacci.Dyadic.exact_one`, `Multinacci.Dyadic.exact_two`,
  `Multinacci.CanonicalPoint.weight_bound`, `Multinacci.CanonicalPoint.tribonacci_weight_bound`
Tags: automata-theory, state-complexity, d-bonacci, numeration-systems
MSC: 68Q45, 68R15
-/

/-
The phase of a legal prefix is its number of trailing ones. The test results
recover this phase from a shifted letter. The cutoff results ask how
long two prefixes in one phase can still be distinguished. The project card
links each declaration to the relevant source version. The indexed machines
attain the state bounds at shifts one and two. The place-value results apply
the positive-input lower bound at a shift one below a weight.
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
