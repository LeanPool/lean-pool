/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.SwitchActions.AllMinima
public import LeanPool.SwitchActions.Arity

/-!
# Motion and interpolation for switches on binary groups

Source: url:https://github.com/Ranbaixin/three-weight-code-involutions/tree/13e2b7fdbfef9f06c5801627ee7016cc14a3825e/results/switch-motion
Authors: Ranbaixin
Status: verified
Main declarations: `DiscreteTheory.Motion.criterion`, `DiscreteTheory.Motion.minimum`,
  `DiscreteTheory.Motion.minimizers`, `DiscreteTheory.Motion.quarter_switch`,
  `DiscreteTheory.Motion.lower`, `DiscreteTheory.Motion.classification`,
  `DiscreteTheory.Motion.exact_test`, `DiscreteTheory.Motion.linear_on_pairs`,
  `DiscreteTheory.Motion.independent_test`, `DiscreteTheory.Motion.cutoff`
Tags: permutation-groups, binary-groups, pair-colorings, coset-switches, motion
MSC: 20B25, 05C25
-/

/-
The motion and interpolation results use the same switch criterion and coset indicators.
Both branches use `DiscreteTheory.Motion.cancel_two` from `CosetMotion`.
The card links each statement to its original theorem in one of the two MIT source trees.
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
