/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

/-! Polynomial decompositions on the fourth interval. -/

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

theorem polynomialPositive13 (s : ℝ) :
    (1 + ((-5 / 3) * s) + ((2 / 3) * (s ^ 2))) = ((1 / 3) + (50 / 3) * ((1 / 2) - s) ^ 2
      + 16 * (s - (7 / 16)) ^ 1 * ((1 / 2) - s) ^ 1) := by
  ring

theorem polynomialNonneg31 (s : ℝ) :
    (1 + ((1 / 3) * s) + ((2 / 3) * (s ^ 2))) = ((163 / 128) + (44 / 3) * (s - (7 /
      16)) ^ 1 * ((1 / 2) - s) ^ 1 + (46 / 3) * (s - (7 / 16)) ^ 2) := by
  ring

theorem polynomialNonneg32 (s : ℝ) :
    (((2 / 3) * s) + ((4 / 9) * (s ^ 3)) + ((4 / 9) * (s ^ 4)) + ((13 / 9) * (s ^ 2)))
      = s ^ 1 * ((1455 / 1024) + (1604 / 3) * (s - (7 / 16)) ^ 1 * ((1 / 2) - s) ^ 2 + (9772 /
      9) * (s - (7 / 16)) ^ 2 * ((1 / 2) - s) ^ 1 + (4964 / 9) * (s - (7 / 16)) ^ 3) := by
  ring

theorem polynomialNonneg33 (s : ℝ) :
    ((2 * s) + ((-2 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 3))) = s ^ 1 * ((11 / 6) + (2 /
      3) * ((1 / 2) - s) ^ 2) := by
  ring

theorem polynomialNonneg34 (s : ℝ) :
    (-1 + (-1 * (s ^ 3)) + (2 * s) + ((-8 / 9) * (s ^ 5)) + ((2 / 3) * (s ^ 2)) + ((4 /
      9) * (s ^ 6)) + ((25 / 9) * (s ^ 4))) = ((39849 / 4194304) + (8869304 / 3) * (s - (7 /
      16)) ^ 1 * ((1 / 2) - s) ^ 5 + (134245252 / 9) * (s - (7 / 16)) ^ 2 * ((1 / 2) - s) ^ 4 +
      (271008944 / 9) * (s - (7 / 16)) ^ 3 * ((1 / 2) - s) ^ 3 + (91213100 / 3) * (s - (7 / 16))
      ^ 4 * ((1 / 2) - s) ^ 2 + (138193256 / 9) * (s - (7 / 16)) ^ 5 * ((1 / 2) - s) ^ 1 +
      (27925564 / 9) * (s - (7 / 16)) ^ 6) := by
  ring

theorem polynomialPositive14 (s : ℝ) :
    (s + (s ^ 2)) = s ^ 1 * ((23 / 16) + 1 * (s - (7 / 16)) ^ 1) := by
  ring

theorem polynomialNonneg35 (s : ℝ) :
    (1 + (-1 * s) + (-1 * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((5 / 3) * (s ^ 2))) =
      ((39809 / 49152) + (13 / 3) * ((1 / 2) - s) ^ 4 + (488 / 3) * (s - (7 / 16)) ^ 2 * ((1 /
      2) - s) ^ 2 + 336 * (s - (7 / 16)) ^ 3 * ((1 / 2) - s) ^ 1 + (508 / 3) * (s - (7 / 16)) ^
      4) := by
  ring

theorem polynomialNonneg36 (s : ℝ) :
    ((s ^ 2) + (-4 * (s ^ 5)) + ((-11 / 3) * (s ^ 3)) + ((-2 / 3) * (s ^ 7)) + ((1 / 9)
      * (s ^ 8)) + ((19 / 9) * (s ^ 6)) + ((46 / 9) * (s ^ 4))) = s ^ 2 * ((11 / 192) + (2482171
      / 3) * ((1 / 2) - s) ^ 6 + (12075664 / 3) * (s - (7 / 16)) ^ 1 * ((1 / 2) - s) ^ 5 +
      (70492096 / 9) * (s - (7 / 16)) ^ 2 * ((1 / 2) - s) ^ 4 + (68577280 / 9) * (s - (7 / 16))
      ^ 3 * ((1 / 2) - s) ^ 3 + (33353728 / 9) * (s - (7 / 16)) ^ 4 * ((1 / 2) - s) ^ 2 + 720896
      * (s - (7 / 16)) ^ 5 * ((1 / 2) - s) ^ 1) := by
  ring

theorem polynomialNonneg37 (s : ℝ) :
    ((s ^ 3) + (2 * s)) = s ^ 1 * ((561 / 256) + 14 * (s - (7 / 16)) ^ 1 * ((1 / 2) -
      s) ^ 1 + 15 * (s - (7 / 16)) ^ 2) := by
  ring

theorem polynomialNonneg38 (s : ℝ) :
    ((s ^ 2) + (s ^ 6) + (4 * (s ^ 4))) = s ^ 2 * ((118113 / 65536) + 15708 * (s - (7 /
      16)) ^ 1 * ((1 / 2) - s) ^ 3 + 48442 * (s - (7 / 16)) ^ 2 * ((1 / 2) - s) ^ 2 + 49788 * (s
      - (7 / 16)) ^ 3 * ((1 / 2) - s) ^ 1 + 17055 * (s - (7 / 16)) ^ 4) := by
  ring

theorem polynomialPositive15 (s : ℝ) :
    s = s ^ 1 * (1) := by
  ring

theorem polynomialNonneg39 (s : ℝ) :
    ((s ^ 2) + (s ^ 3) + (2 * s)) = s ^ 1 * ((673 / 256) + 30 * (s - (7 / 16)) ^ 1 *
      ((1 / 2) - s) ^ 1 + 31 * (s - (7 / 16)) ^ 2) := by
  ring

theorem polynomialNonneg40 (s : ℝ) :
    ((s ^ 2) + (s ^ 6) + (2 * (s ^ 5)) + (4 * (s ^ 3)) + (5 * (s ^ 4))) = s ^ 2 *
      ((256321 / 65536) + 40380 * (s - (7 / 16)) ^ 1 * ((1 / 2) - s) ^ 3 + 123386 * (s - (7 /
      16)) ^ 2 * ((1 / 2) - s) ^ 2 + 125692 * (s - (7 / 16)) ^ 3 * ((1 / 2) - s) ^ 1 + 42687 *
      (s - (7 / 16)) ^ 4) := by
  ring

end ConwaySoifer.Simplified.CoreLocalPolynomials.Decomposition
