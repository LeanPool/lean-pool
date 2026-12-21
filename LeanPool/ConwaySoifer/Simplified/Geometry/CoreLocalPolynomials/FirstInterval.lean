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

namespace ConwaySoifer.Simplified.CoreLocalPolynomials.Decomposition

theorem polynomialPositive1 (s : ℝ) :
    (((1 / 3) * (s ^ 2)) + ((2 / 3) * s)) = s ^ 1 * ((2 / 3) + (1 / 3) * (s - 0) ^ 1) := by
  ring

theorem polynomialNonneg1 (s : ℝ) :
    (1 + ((1 / 3) * s) + ((2 / 3) * (s ^ 2))) = (1 + (4 / 3) * (s - 0) ^ 1 * ((1 / 4) -
      s) ^ 1 + 2 * (s - 0) ^ 2) := by
  ring

theorem polynomialNonneg2 (s : ℝ) :
    (((2 / 3) * s) + ((4 / 9) * (s ^ 3)) + ((4 / 9) * (s ^ 4)) + ((13 / 9) * (s ^ 2)))
      = s ^ 1 * ((2 / 3) + (208 / 9) * (s - 0) ^ 1 * ((1 / 4) - s) ^ 2 + 48 * (s - 0) ^ 2 * ((1
      / 4) - s) ^ 1 + (76 / 3) * (s - 0) ^ 3) := by
  ring

theorem polynomialNonneg3 (s : ℝ) :
    (1 + (s ^ 2) + (-1 * s) + ((-1 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4))) = ((207 /
      256) + 49 * ((1 / 4) - s) ^ 4 + 132 * (s - 0) ^ 1 * ((1 / 4) - s) ^ 3 + 118 * (s - 0) ^ 2
      * ((1 / 4) - s) ^ 2 + (104 / 3) * (s - 0) ^ 3 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg4 (s : ℝ) :
    ((-2 * (s ^ 3)) + (2 * (s ^ 4)) + ((-4 / 3) * (s ^ 5)) + ((-2 / 9) * (s ^ 7)) + ((1
      / 9) * (s ^ 8)) + ((2 / 3) * (s ^ 2)) + ((7 / 9) * (s ^ 6))) = s ^ 2 * ((1121 / 4096) +
      (4829 / 3) * ((1 / 4) - s) ^ 6 + 7610 * (s - 0) ^ 1 * ((1 / 4) - s) ^ 5 + 14417 * (s - 0)
      ^ 2 * ((1 / 4) - s) ^ 4 + 13676 * (s - 0) ^ 3 * ((1 / 4) - s) ^ 3 + (58441 / 9) * (s - 0)
      ^ 4 * ((1 / 4) - s) ^ 2 + 1234 * (s - 0) ^ 5 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialPositive2 (s : ℝ) :
    (1 + (-3 * s) + ((-5 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((7 / 3) * (s ^ 2))) =
      ((95 / 256) + 161 * ((1 / 4) - s) ^ 4 + 452 * (s - 0) ^ 1 * ((1 / 4) - s) ^ 3 + (1282 / 3) *
      (s - 0) ^ 2 * ((1 / 4) - s) ^ 2 + 136 * (s - 0) ^ 3 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg5 (s : ℝ) :
    (1 + (-1 * s) + (-1 * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((5 / 3) * (s ^ 2))) = ((215
      / 256) + 41 * ((1 / 4) - s) ^ 4 + 100 * (s - 0) ^ 1 * ((1 / 4) - s) ^ 3 + (242 / 3) * (s -
      0) ^ 2 * ((1 / 4) - s) ^ 2 + (64 / 3) * (s - 0) ^ 3 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg6 (s : ℝ) :
    ((s ^ 2) + (-4 * (s ^ 5)) + ((-11 / 3) * (s ^ 3)) + ((-2 / 3) * (s ^ 7)) + ((1 / 9)
      * (s ^ 8)) + ((19 / 9) * (s ^ 6)) + ((46 / 9) * (s ^ 4))) = s ^ 2 * ((1425 / 4096) + 2671
      * ((1 / 4) - s) ^ 6 + (36814 / 3) * (s - 0) ^ 1 * ((1 / 4) - s) ^ 5 + (203401 / 9) * (s -
      0) ^ 2 * ((1 / 4) - s) ^ 4 + (187660 / 9) * (s - 0) ^ 3 * ((1 / 4) - s) ^ 3 + (86713 / 9)
      * (s - 0) ^ 4 * ((1 / 4) - s) ^ 2 + (5350 / 3) * (s - 0) ^ 5 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialPositive3 (s : ℝ) :
    (1 + (-2 * s) + ((-5 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((10 / 3) * (s ^ 2))) =
      ((175 / 256) + 81 * ((1 / 4) - s) ^ 4 + 196 * (s - 0) ^ 1 * ((1 / 4) - s) ^ 3 + (466 / 3) *
      (s - 0) ^ 2 * ((1 / 4) - s) ^ 2 + 40 * (s - 0) ^ 3 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg7 (s : ℝ) :
    (1 + (-1 * s) + (3 * (s ^ 2)) + ((-4 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4))) = ((173
      / 192) + (76 / 3) * ((1 / 4) - s) ^ 4 + (112 / 3) * (s - 0) ^ 1 * ((1 / 4) - s) ^ 3 + 8 *
      (s - 0) ^ 2 * ((1 / 4) - s) ^ 2 + (13 / 3) * (s - 0) ^ 4) := by
  ring

theorem polynomialNonneg8 (s : ℝ) :
    ((-7 * (s ^ 3)) + (12 * (s ^ 4)) + ((-26 / 3) * (s ^ 5)) + ((-8 / 9) * (s ^ 7)) +
      ((1 / 9) * (s ^ 8)) + ((11 / 3) * (s ^ 2)) + ((34 / 9) * (s ^ 6))) = s ^ 2 * ((10425 /
      4096) + (13781 / 3) * ((1 / 4) - s) ^ 6 + 20394 * (s - 0) ^ 1 * ((1 / 4) - s) ^ 5 + 36137
      * (s - 0) ^ 2 * ((1 / 4) - s) ^ 4 + (95780 / 3) * (s - 0) ^ 3 * ((1 / 4) - s) ^ 3 +
      (126481 / 9) * (s - 0) ^ 4 * ((1 / 4) - s) ^ 2 + (7390 / 3) * (s - 0) ^ 5 * ((1 / 4) - s)
      ^ 1) := by
  ring

theorem polynomialPositive4 (s : ℝ) :
    (((-1 / 3) * (s ^ 2)) + ((4 / 3) * s)) = s ^ 1 * ((5 / 4) + (1 / 3) * ((1 / 4) - s) ^
      1) := by
  ring

theorem polynomialNonneg9 (s : ℝ) :
    (1 + ((-2 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((4 / 3) * (s ^ 2))) = (1 + (64 /
      3) * (s - 0) ^ 2 * ((1 / 4) - s) ^ 2 + 40 * (s - 0) ^ 3 * ((1 / 4) - s) ^ 1 + 19 * (s - 0)
      ^ 4) := by
  ring

theorem polynomialNonneg10 (s : ℝ) :
    ((2 * s) + ((-16 / 9) * (s ^ 5)) + ((-4 / 9) * (s ^ 7)) + ((-2 / 3) * (s ^ 2)) +
      ((1 / 3) * (s ^ 3)) + ((1 / 9) * (s ^ 8)) + ((4 / 3) * (s ^ 6)) + ((19 / 9) * (s ^ 4))) =
      s ^ 1 * ((30825 / 16384) + 1943 * ((1 / 4) - s) ^ 7 + (32611 / 3) * (s - 0) ^ 1 * ((1 / 4)
      - s) ^ 6 + (74281 / 3) * (s - 0) ^ 2 * ((1 / 4) - s) ^ 5 + (263629 / 9) * (s - 0) ^ 3 *
      ((1 / 4) - s) ^ 4 + 18853 * (s - 0) ^ 4 * ((1 / 4) - s) ^ 3 + 6179 * (s - 0) ^ 5 * ((1 /
      4) - s) ^ 2 + 785 * (s - 0) ^ 6 * ((1 / 4) - s) ^ 1) := by
  ring

end ConwaySoifer.Simplified.CoreLocalPolynomials.Decomposition
