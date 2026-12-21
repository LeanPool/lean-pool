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

namespace ConwaySoifer.Simplified.BridgeLocalPolynomials.Decomposition

theorem polynomialPositive15 (s : ℝ) :
    (((2 / 3) * (s ^ 2)) + ((4 / 3) * s)) = s ^ 1 * ((3 / 2) + (2 / 3) * (s - (1 / 4)) ^
      1) := by
  ring

theorem polynomialNonneg41 (s : ℝ) :
    (1 + ((-2 / 3) * (s ^ 2)) + ((2 / 3) * s)) = ((9 / 8) + 4 * (s - (1 / 4)) ^ 1 * ((1
      / 3) - s) ^ 1 + (10 / 3) * (s - (1 / 4)) ^ 2) := by
  ring

theorem polynomialNonneg42 (s : ℝ) :
    (((-8 / 9) * (s ^ 2)) + ((-8 / 9) * (s ^ 3)) + ((4 / 3) * s) + ((4 / 9) * (s ^ 4)))
      = s ^ 1 * ((232 / 243) + (1676 / 9) * ((1 / 3) - s) ^ 3 + (1136 / 3) * (s - (1 / 4)) ^ 1 *
      ((1 / 3) - s) ^ 2 + 192 * (s - (1 / 4)) ^ 2 * ((1 / 3) - s) ^ 1) := by
  ring

theorem polynomialNonneg43 (s : ℝ) :
    (1 + (s ^ 2) + (-1 * s) + (2 * (s ^ 3))) = ((121 / 144) + 6 * ((1 / 3) - s) ^ 3 +
      12 * (s - (1 / 4)) ^ 2 * ((1 / 3) - s) ^ 1 + 20 * (s - (1 / 4)) ^ 3) := by
  ring

theorem polynomialNonneg44 (s : ℝ) :
    ((4 * (s ^ 5)) + (4 * (s ^ 6)) + ((-10 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 2)) + ((2
      / 3) * (s ^ 3))) = s ^ 2 * ((45 / 64) + 168 * (s - (1 / 4)) ^ 2 * ((1 / 3) - s) ^ 2 + 432
      * (s - (1 / 4)) ^ 3 * ((1 / 3) - s) ^ 1 + 268 * (s - (1 / 4)) ^ 4) := by
  ring

theorem polynomialPositive16 (s : ℝ) :
    (1 + ((-4 / 3) * s) + ((-1 / 3) * (s ^ 4)) + ((4 / 3) * (s ^ 3)) + ((7 / 3) * (s ^
      2))) = ((213 / 256) + 108 * (s - (1 / 4)) ^ 1 * ((1 / 3) - s) ^ 3 + 786 * (s - (1 / 4)) ^ 2
      * ((1 / 3) - s) ^ 2 + 1260 * (s - (1 / 4)) ^ 3 * ((1 / 3) - s) ^ 1 + (1745 / 3) * (s - (1 /
      4)) ^ 4) := by
  ring

theorem polynomialNonneg45 (s : ℝ) :
    (1 + ((-5 / 3) * s) + ((-2 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 3)) + ((11 / 3) * (s ^
      2))) = ((105 / 128) + 432 * (s - (1 / 4)) ^ 1 * ((1 / 3) - s) ^ 3 + 1860 * (s - (1 / 4)) ^
      2 * ((1 / 3) - s) ^ 2 + 2424 * (s - (1 / 4)) ^ 3 * ((1 / 3) - s) ^ 1 + (2986 / 3) * (s -
      (1 / 4)) ^ 4) := by
  ring

theorem polynomialNonneg46 (s : ℝ) :
    (((-110 / 9) * (s ^ 3)) + ((-40 / 9) * (s ^ 6)) + ((-8 / 9) * (s ^ 7)) + ((-4 / 3)
      * s) + ((4 / 9) * (s ^ 8)) + ((64 / 9) * (s ^ 5)) + ((70 / 9) * (s ^ 2)) + ((86 / 9) * (s
      ^ 4))) = s ^ 1 * ((81 / 4096) + 11381148 * (s - (1 / 4)) ^ 1 * ((1 / 3) - s) ^ 6 +
      67508964 * (s - (1 / 4)) ^ 2 * ((1 / 3) - s) ^ 5 + 167111100 * (s - (1 / 4)) ^ 3 * ((1 /
      3) - s) ^ 4 + 220979388 * (s - (1 / 4)) ^ 4 * ((1 / 3) - s) ^ 3 + 164643236 * (s - (1 /
      4)) ^ 5 * ((1 / 3) - s) ^ 2 + (196604324 / 3) * (s - (1 / 4)) ^ 6 * ((1 / 3) - s) ^ 1 +
      (97988788 / 9) * (s - (1 / 4)) ^ 7) := by
  ring

theorem polynomialNonneg47 (s : ℝ) :
    (1 + (-1 * s) + (3 * (s ^ 2))) = ((15 / 16) + 6 * (s - (1 / 4)) ^ 1 * ((1 / 3) - s)
      ^ 1 + 9 * (s - (1 / 4)) ^ 2) := by
  ring

theorem polynomialNonneg48 (s : ℝ) :
    (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 2)) + ((26 / 3) * (s ^ 4))) = s ^ 2 * ((3
      / 8) + 12 * (s - (1 / 4)) ^ 1 * ((1 / 3) - s) ^ 1 + (62 / 3) * (s - (1 / 4)) ^ 2) := by
  ring

theorem polynomialPositive17 (s : ℝ) :
    (1 + ((-7 / 3) * s) + ((1 / 3) * (s ^ 2))) = ((7 / 27) + (77 / 3) * ((1 / 3) - s) ^ 2
      + (76 / 3) * (s - (1 / 4)) ^ 1 * ((1 / 3) - s) ^ 1) := by
  ring

theorem polynomialNonneg49 (s : ℝ) :
    (1 + (-2 * (s ^ 3)) + (5 * (s ^ 2)) + ((-4 / 3) * s) + ((1 / 3) * (s ^ 4))) = ((243
      / 256) + 1404 * (s - (1 / 4)) ^ 1 * ((1 / 3) - s) ^ 3 + 4734 * (s - (1 / 4)) ^ 2 * ((1 /
      3) - s) ^ 2 + 5236 * (s - (1 / 4)) ^ 3 * ((1 / 3) - s) ^ 1 + (5719 / 3) * (s - (1 / 4)) ^
      4) := by
  ring

theorem polynomialNonneg50 (s : ℝ) :
    (((-188 / 9) * (s ^ 5)) + ((-44 / 3) * (s ^ 3)) + ((-4 / 3) * (s ^ 7)) + ((-2 / 3)
      * s) + ((1 / 9) * (s ^ 8)) + ((22 / 3) * (s ^ 6)) + ((49 / 9) * (s ^ 2)) + ((92 / 3) * (s
      ^ 4))) = s ^ 1 * ((2985 / 16384) + 8035767 * (s - (1 / 4)) ^ 1 * ((1 / 3) - s) ^ 6 +
      48605265 * (s - (1 / 4)) ^ 2 * ((1 / 3) - s) ^ 5 + 122779287 * (s - (1 / 4)) ^ 3 * ((1 /
      3) - s) ^ 4 + 165757527 * (s - (1 / 4)) ^ 4 * ((1 / 3) - s) ^ 3 + 126113793 * (s - (1 /
      4)) ^ 5 * ((1 / 3) - s) ^ 2 + (153781249 / 3) * (s - (1 / 4)) ^ 6 * ((1 / 3) - s) ^ 1 +
      (78249253 / 9) * (s - (1 / 4)) ^ 7) := by
  ring

end ConwaySoifer.Simplified.BridgeLocalPolynomials.Decomposition
