/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

/-! Polynomial decompositions on the first interval. -/

/-
Adapted from https://github.com/AnanasClassic/conway-soifer-n3-lean
at b71b1d22b6f7ebb0f0173fc70a66075f44c86ce6 (public release: 11 September 2026).
The original MIT grant is retained below; the Lean Pool adaptation is released under Apache 2.0.

MIT License

Copyright (c) 2026 Vladislav Kuznetsov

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

public section

namespace ConwaySoifer.Simplified.BridgeLocalPolynomials.Decomposition

theorem polynomialPositive1 (s : ℝ) :
    (((2 / 3) * (s ^ 2)) + ((4 / 3) * s)) = s ^ 1 * ((4 / 3) + (2 / 3) * (s - 0) ^ 1) := by
  ring

theorem polynomialNonneg1 (s : ℝ) :
    (1 + ((-2 / 3) * (s ^ 2)) + ((2 / 3) * s)) = (1 + 4 * (s - 0) ^ 1 * ((1 / 6) - s) ^
      1 + (10 / 3) * (s - 0) ^ 2) := by
  ring

theorem polynomialNonneg2 (s : ℝ) :
    (((-8 / 9) * (s ^ 2)) + ((-8 / 9) * (s ^ 3)) + ((4 / 3) * s) + ((4 / 9) * (s ^ 4)))
      = s ^ 1 * ((565 / 486) + (332 / 9) * ((1 / 6) - s) ^ 3 + (236 / 3) * (s - 0) ^ 1 * ((1 /
      6) - s) ^ 2 + (124 / 3) * (s - 0) ^ 2 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialNonneg3 (s : ℝ) :
    (1 + (s ^ 2) + (-1 * s) + (2 * (s ^ 3))) = ((47 / 54) + 28 * ((1 / 6) - s) ^ 3 + 48
      * (s - 0) ^ 1 * ((1 / 6) - s) ^ 2 + 18 * (s - 0) ^ 2 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialNonneg4 (s : ℝ) :
    ((4 * (s ^ 5)) + (4 * (s ^ 6)) + ((-10 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 2)) + ((2
      / 3) * (s ^ 3))) = s ^ 2 * ((2 / 3) + 144 * (s - 0) ^ 1 * ((1 / 6) - s) ^ 3 + 312 * (s -
      0) ^ 2 * ((1 / 6) - s) ^ 2 + 216 * (s - 0) ^ 3 * ((1 / 6) - s) ^ 1 + 52 * (s - 0) ^ 4) := by
  ring

theorem polynomialPositive2 (s : ℝ) :
    (s + ((-8 / 3) * (s ^ 2)) + ((1 / 3) * (s ^ 4)) + ((4 / 3) * (s ^ 3))) = s ^ 1 *
      ((385 / 648) + (263 / 3) * ((1 / 6) - s) ^ 3 + 167 * (s - 0) ^ 1 * ((1 / 6) - s) ^ 2 + 79 *
      (s - 0) ^ 2 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialNonneg5 (s : ℝ) :
    (s + ((-4 / 3) * (s ^ 3)) + ((-1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4))) = s ^ 1 *
      ((295 / 324) + (58 / 3) * ((1 / 6) - s) ^ 3 + 46 * (s - 0) ^ 1 * ((1 / 6) - s) ^ 2 + 26 *
      (s - 0) ^ 2 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialNonneg6 (s : ℝ) :
    (((-32 / 9) * (s ^ 4)) + ((-16 / 9) * (s ^ 7)) + ((4 / 3) * (s ^ 3)) + ((4 / 3) *
      (s ^ 6)) + ((4 / 9) * (s ^ 8)) + ((20 / 9) * (s ^ 5))) = s ^ 3 * ((14125 / 17496) + (36812
      / 9) * ((1 / 6) - s) ^ 5 + (142588 / 9) * (s - 0) ^ 1 * ((1 / 6) - s) ^ 4 + (206552 / 9) *
      (s - 0) ^ 2 * ((1 / 6) - s) ^ 3 + (132680 / 9) * (s - 0) ^ 3 * ((1 / 6) - s) ^ 2 + (31900
      / 9) * (s - 0) ^ 4 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialPositive3 (s : ℝ) :
    (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4)) + ((8 / 3) * (s ^ 2))) = s ^ 2 * ((115 /
      54) + (58 / 3) * ((1 / 6) - s) ^ 2 + (56 / 3) * (s - 0) ^ 1 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialNonneg7 (s : ℝ) :
    (s + ((-8 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 2)) + ((4 / 3) * (s ^ 4))) = s ^ 1 *
      ((80 / 81) + (8 / 3) * ((1 / 6) - s) ^ 3 + 20 * (s - 0) ^ 1 * ((1 / 6) - s) ^ 2 + 16 * (s
      - 0) ^ 2 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialNonneg8 (s : ℝ) :
    ((8 * (s ^ 6)) + ((-64 / 9) * (s ^ 7)) + ((-56 / 9) * (s ^ 4)) + ((8 / 3) * (s ^
      3)) + ((8 / 9) * (s ^ 5)) + ((16 / 9) * (s ^ 8))) = s ^ 3 * ((7375 / 4374) + (68624 / 9) *
      ((1 / 6) - s) ^ 5 + (270544 / 9) * (s - 0) ^ 1 * ((1 / 6) - s) ^ 4 + (397664 / 9) * (s -
      0) ^ 2 * ((1 / 6) - s) ^ 3 + (258560 / 9) * (s - 0) ^ 3 * ((1 / 6) - s) ^ 2 + (62800 / 9)
      * (s - 0) ^ 4 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialNonneg9 (s : ℝ) :
    (1 + (-1 * s) + (3 * (s ^ 2))) = ((11 / 12) + 3 * ((1 / 6) - s) ^ 2) := by
  ring

theorem polynomialNonneg10 (s : ℝ) :
    (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 2)) + ((26 / 3) * (s ^ 4))) = s ^ 2 * ((19
      / 54) + (34 / 3) * ((1 / 6) - s) ^ 2 + (8 / 3) * (s - 0) ^ 1 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialPositive4 (s : ℝ) :
    ((-2 * (s ^ 2)) + (2 * (s ^ 3)) + ((-1 / 3) * (s ^ 4)) + ((1 / 3) * s)) = s ^ 1 *
      ((35 / 648) + (181 / 3) * ((1 / 6) - s) ^ 3 + 109 * (s - 0) ^ 1 * ((1 / 6) - s) ^ 2 + 49 *
      (s - 0) ^ 2 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialNonneg11 (s : ℝ) :
    ((-1 * (s ^ 2)) + ((1 / 3) * (s ^ 4)) + ((2 / 3) * s)) = s ^ 1 * ((325 / 648) +
      (107 / 3) * ((1 / 6) - s) ^ 3 + 71 * (s - 0) ^ 1 * ((1 / 6) - s) ^ 2 + 35 * (s - 0) ^ 2 *
      ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialNonneg12 (s : ℝ) :
    (((-2 / 3) * (s ^ 3)) + ((-2 / 3) * (s ^ 6)) + ((1 / 9) * (s ^ 2)) + ((1 / 9) * (s
      ^ 8)) + ((2 / 3) * (s ^ 4)) + ((4 / 9) * (s ^ 5))) = s ^ 2 * ((8425 / 419904) + (38231 /
      9) * ((1 / 6) - s) ^ 6 + (60910 / 3) * (s - 0) ^ 1 * ((1 / 6) - s) ^ 5 + (115987 / 3) * (s
      - 0) ^ 2 * ((1 / 6) - s) ^ 4 + (330028 / 9) * (s - 0) ^ 3 * ((1 / 6) - s) ^ 3 + (51979 /
      3) * (s - 0) ^ 4 * ((1 / 6) - s) ^ 2 + (9790 / 3) * (s - 0) ^ 5 * ((1 / 6) - s) ^ 1) := by
  ring

theorem polynomialPositive5 (s : ℝ) :
    (((-1 / 3) * (s ^ 2)) + ((1 / 3) * s)) = s ^ 1 * ((5 / 18) + (1 / 3) * ((1 / 6) - s)
      ^ 1) := by
  ring

end ConwaySoifer.Simplified.BridgeLocalPolynomials.Decomposition
