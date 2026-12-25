/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.BinarySolution
public import LeanPool.FactorComparisons.FactorOrder
public import LeanPool.FactorComparisons.FactorialSolution
public import LeanPool.FactorComparisons.Palette
public import LeanPool.FactorComparisons.Solution

/-!
# State bounds for comparing factors of automatic sequences

Source: url:https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/54d9b85026a03c31fe3311bbf34faae5fda00fd1/results/factor-order
Authors: Ranbaixin
Status: verified
Main declarations: `FactorBound.factor_upper`, `FactorBound.factorial_lower`,
  `FactorBound.binary_lower`, `FactorBound.Unanimity.lcm_lower`,
  `FactorBound.Unanimity.phase_lower`, `FactorBound.above_landau`, `FactorBound.Many.partitions`,
  `FactorBound.Many.rows`, `FactorBound.many_factorials`, `FactorBound.Many.palette`
Tags: automata-theory, automatic-sequences, state-complexity, factor-equality
MSC: 68Q45, 68R15
-/

/-
The source listed above supplies the fixed-base results. The partition bound and
the earlier two lower bounds come from separate snapshots of the same repository.
A fourth snapshot supplies the bounds from transversal partitions. The project
card links each result to its proof. The three Palomar records in the metadata
cover only the earlier snapshots.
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
