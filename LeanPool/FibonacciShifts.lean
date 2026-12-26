/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Solution
public import LeanPool.FibonacciShifts.OverRing
public import LeanPool.FibonacciShifts.Aggregate
public import LeanPool.FibonacciShifts.SharpCount

/-!
# State counts and linear representations for shifts of the Fibonacci word

Source: url:https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/39effc94c79cf8218fb2514ee0cf3827a934e4cc/results/fibonacci-msd
Authors: Ranbaixin
Status: verified
Main declarations: `FibShift.exact_msd`, `FibShift.small_msd`, `FibShift.fibonacci_regular`,
  `FibShift.exact_domain`, `FibShift.morphic_word`, `FibShift.ZeroExtension.minimal_dimension`,
  `FibShift.LegalSeries.minimal_dimension`, `FibShift.Over.minimal_zero`,
  `FibShift.Over.minimal_legal`, `FibShift.Distribution.bounds`, `FibShift.Distribution.endpoints`,
  `FibShift.Distribution.last_iff`, `FibShift.Distribution.tail`, `FibShift.Distribution.frequency`,
  `FibShift.Distribution.total`, `FibShift.Distribution.all_prefixes`,
  `FibShift.Distribution.outside`, `FibShift.Distribution.cutoff_weights`,
  `FibShift.Over.zero_separated`, `FibShift.Over.legal_separated`, `FibShift.Over.one_iff`,
  `FibShift.Over.legal_two`, `FibShift.Over.zero_low`
Tags: automata-theory, state-complexity, fibonacci-word, zeckendorf-representation, hankel-matrices
MSC: 68Q45, 68R15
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
