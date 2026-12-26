/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Profiles
public import LeanPool.FiniteWindows.TwoStarts

/-!
# Row overlaps and reliable tests for occurrences in finite words

Source: url:https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/dc10de79c4f2e589aca7cfc2709cca9898e381b9/results/factor-tables
Authors: Ranbaixin
Status: verified
Main declarations: `DiscreteTheory.Rows.extremal_overlap`, `DiscreteTheory.Rows.isolated_bound`,
  `DiscreteTheory.Rows.cyclic_pulses`, `DiscreteTheory.Rows.all_shifts`,
  `DiscreteTheory.Rows.response_bound`, `DiscreteTheory.Rows.optimal_mask`,
  `DiscreteTheory.Rows.weak_mask`, `DiscreteTheory.Rows.fixed_start`,
  `DiscreteTheory.Rows.optimal_at`, `DiscreteTheory.Rows.optimal_two`
Tags: finite-words, pattern-matching, periodicity, combinatorics-on-words
MSC: 68R15, 68Q45
-/

/-
The entry link gives the row comparisons. The five mask results come from the companion
factor-masks development at commit 31485ba5e62dae3602db21609ec5a418151ad12c in the same
repository. The project card links each theorem to its original source line.

Both developments use the RepeatBlock module to extend local periods on finite words.
The first bounds responses for prescribed tables. The second characterizes positions that
suffice to verify an occurrence when a lower bound on the number of hits is known.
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
