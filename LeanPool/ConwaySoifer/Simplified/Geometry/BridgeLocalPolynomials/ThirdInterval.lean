/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

/-! Polynomial decompositions on the third interval. -/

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

theorem polynomialPositive11 (s : ℝ) :
    (((1 / 3) * (s ^ 2)) + ((5 / 3) * s)) = s ^ 1 * ((125 / 72) + (1 / 3) * (s - (5 /
      24)) ^ 1) := by
  ring

theorem polynomialNonneg27 (s : ℝ) :
    (1 + ((-2 / 3) * (s ^ 2)) + ((2 / 3) * s)) = ((959 / 864) + (28 / 3) * (s - (5 /
      24)) ^ 1 * ((1 / 4) - s) ^ 1 + (26 / 3) * (s - (5 / 24)) ^ 2) := by
  ring

theorem polynomialNonneg28 (s : ℝ) :
    (((-8 / 9) * (s ^ 2)) + ((-8 / 9) * (s ^ 3)) + ((4 / 3) * s) + ((4 / 9) * (s ^ 4)))
      = s ^ 1 * ((17 / 16) + (6356 / 9) * ((1 / 4) - s) ^ 3 + (4280 / 3) * (s - (5 / 24)) ^ 1 *
      ((1 / 4) - s) ^ 2 + 720 * (s - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg29 (s : ℝ) :
    (1 + ((-2 / 3) * s) + ((1 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 3)) + ((5 / 3) * (s ^
      2))) = ((935713 / 995328) + (5252 / 3) * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 3 + 6502 *
      (s - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 2 + (23324 / 3) * (s - (5 / 24)) ^ 3 * ((1 / 4) - s)
      ^ 1 + (9071 / 3) * (s - (5 / 24)) ^ 4) := by
  ring

theorem polynomialNonneg30 (s : ℝ) :
    (((-20 / 9) * (s ^ 3)) + ((-1 / 3) * s) + ((1 / 9) * (s ^ 8)) + ((4 / 9) * (s ^ 7))
      + ((14 / 9) * (s ^ 6)) + ((16 / 9) * (s ^ 5)) + ((20 / 9) * (s ^ 4)) + ((22 / 9) * (s ^
      2))) = s ^ 1 * ((4275059213 / 41278242816) + (3247106047 / 9) * (s - (5 / 24)) ^ 1 * ((1 /
      4) - s) ^ 6 + (6489046609 / 3) * (s - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 5 + (48642445505 /
      9) * (s - (5 / 24)) ^ 3 * ((1 / 4) - s) ^ 4 + (64840967849 / 9) * (s - (5 / 24)) ^ 4 * ((1
      / 4) - s) ^ 3 + (16211016517 / 3) * (s - (5 / 24)) ^ 5 * ((1 / 4) - s) ^ 2 + (19459914853
      / 9) * (s - (5 / 24)) ^ 6 * ((1 / 4) - s) ^ 1 + (3245421427 / 9) * (s - (5 / 24)) ^ 7) := by
  ring

theorem polynomialPositive12 (s : ℝ) :
    (s + ((-7 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4))) = s ^ 1 * ((15
      / 32) + (3322 / 3) * ((1 / 4) - s) ^ 3 + 2188 * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 2 +
      1080 * (s - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg31 (s : ℝ) :
    (1 + ((-1 / 3) * s) + ((1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4)) + ((4 / 3) * (s ^
      3))) = ((476929 / 497664) + (136 / 3) * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 3 + 908 * (s
      - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 2 + (5176 / 3) * (s - (5 / 24)) ^ 3 * ((1 / 4) - s) ^ 1
      + (2590 / 3) * (s - (5 / 24)) ^ 4) := by
  ring

theorem polynomialNonneg32 (s : ℝ) :
    (((-5 / 9) * (s ^ 2)) + ((1 / 3) * s) + ((2 / 9) * (s ^ 4)) + ((4 / 9) * (s ^ 5)) +
      ((4 / 9) * (s ^ 8)) + ((10 / 9) * (s ^ 3)) + ((16 / 9) * (s ^ 7)) + ((20 / 9) * (s ^ 6)))
      = s ^ 1 * ((3245332751 / 12039487488) + (38200580 / 63) * ((1 / 4) - s) ^ 7 + 170520 * (s
      - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 5 + (68124424 / 3) * (s - (5 / 24)) ^ 3 * ((1 / 4) - s)
      ^ 4 + (203882728 / 3) * (s - (5 / 24)) ^ 4 * ((1 / 4) - s) ^ 3 + 82075400 * (s - (5 / 24))
      ^ 5 * ((1 / 4) - s) ^ 2 + (138010760 / 3) * (s - (5 / 24)) ^ 6 * ((1 / 4) - s) ^ 1 +
      (209114504 / 21) * (s - (5 / 24)) ^ 7) := by
  ring

theorem polynomialNonneg33 (s : ℝ) :
    (s + ((-4 / 3) * (s ^ 3)) + ((-1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4))) = s ^ 1 *
      ((27 / 32) + (1450 / 3) * ((1 / 4) - s) ^ 3 + 988 * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 2
      + 504 * (s - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg34 (s : ℝ) :
    (((-32 / 9) * (s ^ 4)) + ((-16 / 9) * (s ^ 7)) + ((4 / 3) * (s ^ 3)) + ((4 / 3) *
      (s ^ 6)) + ((4 / 9) * (s ^ 8)) + ((20 / 9) * (s ^ 5))) = s ^ 3 * ((153 / 256) + (7185620 /
      9) * ((1 / 4) - s) ^ 5 + (9471656 / 3) * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 4 + 4681248
      * (s - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 3 + 3084480 * (s - (5 / 24)) ^ 3 * ((1 / 4) - s) ^
      2 + 762048 * (s - (5 / 24)) ^ 4 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialPositive13 (s : ℝ) :
    (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4)) + ((8 / 3) * (s ^ 2))) = s ^ 2 * ((15 /
      8) + (218 / 3) * ((1 / 4) - s) ^ 2 + 72 * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg35 (s : ℝ) :
    (s + ((-8 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 2)) + ((4 / 3) * (s ^ 4))) = s ^ 1 *
      ((15 / 16) + (1172 / 3) * ((1 / 4) - s) ^ 3 + 824 * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 2
      + 432 * (s - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg36 (s : ℝ) :
    ((8 * (s ^ 6)) + ((-64 / 9) * (s ^ 7)) + ((-56 / 9) * (s ^ 4)) + ((8 / 3) * (s ^
      3)) + ((8 / 9) * (s ^ 5)) + ((16 / 9) * (s ^ 8))) = s ^ 3 * ((81 / 64) + (14545232 / 9) *
      ((1 / 4) - s) ^ 5 + (19215008 / 3) * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 4 + 9516672 * (s
      - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 3 + 6283008 * (s - (5 / 24)) ^ 3 * ((1 / 4) - s) ^ 2 +
      1555200 * (s - (5 / 24)) ^ 4 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg37 (s : ℝ) :
    (1 + (-1 * s) + (3 * (s ^ 2))) = ((59 / 64) + 6 * (s - (5 / 24)) ^ 1 * ((1 / 4) -
      s) ^ 1 + 9 * (s - (5 / 24)) ^ 2) := by
  ring

theorem polynomialNonneg38 (s : ℝ) :
    (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 2)) + ((26 / 3) * (s ^ 4))) = s ^ 2 *
      ((301 / 864) + (20 / 3) * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 1 + (46 / 3) * (s - (5 /
      24)) ^ 2) := by
  ring

theorem polynomialPositive14 (s : ℝ) :
    (1 + ((-7 / 3) * s) + ((1 / 3) * (s ^ 2))) = ((7 / 16) + (157 / 3) * ((1 / 4) - s) ^
      2 + 52 * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 1) := by
  ring

theorem polynomialNonneg39 (s : ℝ) :
    (1 + (-2 * (s ^ 3)) + (5 * (s ^ 2)) + ((-4 / 3) * s) + ((1 / 3) * (s ^ 4))) =
      ((917473 / 995328) + (20804 / 3) * (s - (5 / 24)) ^ 1 * ((1 / 4) - s) ^ 3 + 23014 * (s -
      (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 2 + (75548 / 3) * (s - (5 / 24)) ^ 3 * ((1 / 4) - s) ^ 1 +
      (27311 / 3) * (s - (5 / 24)) ^ 4) := by
  ring

theorem polynomialNonneg40 (s : ℝ) :
    (((-188 / 9) * (s ^ 5)) + ((-44 / 3) * (s ^ 3)) + ((-4 / 3) * (s ^ 7)) + ((-2 / 3)
      * s) + ((1 / 9) * (s ^ 8)) + ((22 / 3) * (s ^ 6)) + ((49 / 9) * (s ^ 2)) + ((92 / 3) * (s
      ^ 4))) = s ^ 1 * ((2961071501 / 41278242816) + (4535198719 / 9) * (s - (5 / 24)) ^ 1 * ((1
      / 4) - s) ^ 6 + (9062909137 / 3) * (s - (5 / 24)) ^ 2 * ((1 / 4) - s) ^ 5 + (67964054081 /
      9) * (s - (5 / 24)) ^ 3 * ((1 / 4) - s) ^ 4 + (90671164457 / 9) * (s - (5 / 24)) ^ 4 * ((1
      / 4) - s) ^ 3 + (22696164037 / 3) * (s - (5 / 24)) ^ 5 * ((1 / 4) - s) ^ 2 + (27287262181
      / 9) * (s - (5 / 24)) ^ 6 * ((1 / 4) - s) ^ 1 + (4559409139 / 9) * (s - (5 / 24)) ^ 7) := by
  ring

end ConwaySoifer.Simplified.BridgeLocalPolynomials.Decomposition
