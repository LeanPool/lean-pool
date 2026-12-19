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

namespace ConwaySoifer.Simplified.CoreLocalPolynomials.Decomposition

theorem polynomialPositive9 (s : ℝ) :
    (((1 / 3) * (s ^ 2)) + ((2 / 3) * s)) = s ^ 1 * ((19 / 24) + (1 / 3) * (s - (3 / 8))
      ^ 1) := by
  ring

theorem polynomialNonneg21 (s : ℝ) :
    (1 + ((1 / 3) * s) + ((2 / 3) * (s ^ 2))) = ((39 / 32) + (40 / 3) * (s - (3 / 8)) ^
      1 * ((7 / 16) - s) ^ 1 + 14 * (s - (3 / 8)) ^ 2) := by
  ring

theorem polynomialNonneg22 (s : ℝ) :
    (((2 / 3) * s) + ((4 / 9) * (s ^ 3)) + ((4 / 9) * (s ^ 4)) + ((13 / 9) * (s ^ 2)))
      = s ^ 1 * ((497 / 384) + (4528 / 9) * (s - (3 / 8)) ^ 1 * ((7 / 16) - s) ^ 2 + (3064 / 3)
      * (s - (3 / 8)) ^ 2 * ((7 / 16) - s) ^ 1 + (1556 / 3) * (s - (3 / 8)) ^ 3) := by
  ring

theorem polynomialNonneg23 (s : ℝ) :
    (1 + (s ^ 2) + (-1 * s) + ((-1 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4))) = ((48379 /
      65536) + 1077 * ((7 / 16) - s) ^ 4 + 2996 * (s - (3 / 8)) ^ 1 * ((7 / 16) - s) ^ 3 + 2758
      * (s - (3 / 8)) ^ 2 * ((7 / 16) - s) ^ 2 + (2516 / 3) * (s - (3 / 8)) ^ 3 * ((7 / 16) - s)
      ^ 1) := by
  ring

theorem polynomialNonneg24 (s : ℝ) :
    ((-2 * (s ^ 3)) + (2 * (s ^ 4)) + ((-4 / 3) * (s ^ 5)) + ((-2 / 9) * (s ^ 7)) + ((1
      / 9) * (s ^ 8)) + ((2 / 3) * (s ^ 2)) + ((7 / 9) * (s ^ 6))) = s ^ 2 * ((1485417 /
      16777216) + (2673029 / 3) * ((7 / 16) - s) ^ 6 + 4386122 * (s - (3 / 8)) ^ 1 * ((7 / 16) -
      s) ^ 5 + 8635721 * (s - (3 / 8)) ^ 2 * ((7 / 16) - s) ^ 4 + (25501124 / 3) * (s - (3 / 8))
      ^ 3 * ((7 / 16) - s) ^ 3 + (37647229 / 9) * (s - (3 / 8)) ^ 4 * ((7 / 16) - s) ^ 2 +
      (2469778 / 3) * (s - (3 / 8)) ^ 5 * ((7 / 16) - s) ^ 1) := by
  ring

theorem polynomialPositive10 (s : ℝ) :
    (1 + (-3 * s) + ((-5 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((7 / 3) * (s ^ 2))) =
      ((443 / 65536) + 7541 * ((7 / 16) - s) ^ 4 + 22452 * (s - (3 / 8)) ^ 1 * ((7 / 16) - s) ^ 3
      + (66898 / 3) * (s - (3 / 8)) ^ 2 * ((7 / 16) - s) ^ 2 + 7388 * (s - (3 / 8)) ^ 3 * ((7 /
      16) - s) ^ 1) := by
  ring

theorem polynomialNonneg25 (s : ℝ) :
    (1 + (-1 * s) + (-1 * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((5 / 3) * (s ^ 2))) =
      ((53083 / 65536) + 213 * ((7 / 16) - s) ^ 4 + 436 * (s - (3 / 8)) ^ 1 * ((7 / 16) - s) ^ 3
      + (722 / 3) * (s - (3 / 8)) ^ 2 * ((7 / 16) - s) ^ 2 + (52 / 3) * (s - (3 / 8)) ^ 3 * ((7
      / 16) - s) ^ 1) := by
  ring

theorem polynomialNonneg26 (s : ℝ) :
    ((s ^ 2) + (-4 * (s ^ 5)) + ((-11 / 3) * (s ^ 3)) + ((-2 / 3) * (s ^ 7)) + ((1 / 9)
      * (s ^ 8)) + ((19 / 9) * (s ^ 6)) + ((46 / 9) * (s ^ 4))) = s ^ 2 * ((1788585 / 16777216)
      + 1062295 * ((7 / 16) - s) ^ 6 + (15546206 / 3) * (s - (3 / 8)) ^ 1 * ((7 / 16) - s) ^ 5 +
      (91006417 / 9) * (s - (3 / 8)) ^ 2 * ((7 / 16) - s) ^ 4 + (88791628 / 9) * (s - (3 / 8)) ^
      3 * ((7 / 16) - s) ^ 3 + (43315261 / 9) * (s - (3 / 8)) ^ 4 * ((7 / 16) - s) ^ 2 +
      (2817362 / 3) * (s - (3 / 8)) ^ 5 * ((7 / 16) - s) ^ 1) := by
  ring

theorem polynomialPositive11 (s : ℝ) :
    (1 + (-2 * s) + ((-5 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((10 / 3) * (s ^ 2))) =
      ((93551 / 147456) + (1780 / 9) * ((7 / 16) - s) ^ 4 + (2224 / 9) * (s - (3 / 8)) ^ 1 * ((7 /
      16) - s) ^ 3 + (280 / 9) * (s - (3 / 8)) ^ 3 * ((7 / 16) - s) ^ 1 + (727 / 9) * (s - (3 /
      8)) ^ 4) := by
  ring

theorem polynomialNonneg27 (s : ℝ) :
    (1 + (-1 * s) + (3 * (s ^ 2)) + ((-4 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4))) =
      ((4027 / 4096) + 3104 * (s - (3 / 8)) ^ 1 * ((7 / 16) - s) ^ 3 + 9768 * (s - (3 / 8)) ^ 2
      * ((7 / 16) - s) ^ 2 + (30632 / 3) * (s - (3 / 8)) ^ 3 * ((7 / 16) - s) ^ 1 + 3547 * (s -
      (3 / 8)) ^ 4) := by
  ring

theorem polynomialNonneg28 (s : ℝ) :
    ((-7 * (s ^ 3)) + (12 * (s ^ 4)) + ((-26 / 3) * (s ^ 5)) + ((-8 / 9) * (s ^ 7)) +
      ((1 / 9) * (s ^ 8)) + ((11 / 3) * (s ^ 2)) + ((34 / 9) * (s ^ 6))) = s ^ 2 * ((38591433 /
      16777216) + (2029925 / 3) * ((7 / 16) - s) ^ 6 + 3071754 * (s - (3 / 8)) ^ 1 * ((7 / 16) -
      s) ^ 5 + 5536937 * (s - (3 / 8)) ^ 2 * ((7 / 16) - s) ^ 4 + (14838340 / 3) * (s - (3 / 8))
      ^ 3 * ((7 / 16) - s) ^ 3 + (19667101 / 9) * (s - (3 / 8)) ^ 4 * ((7 / 16) - s) ^ 2 +
      (1142834 / 3) * (s - (3 / 8)) ^ 5 * ((7 / 16) - s) ^ 1) := by
  ring

theorem polynomialPositive12 (s : ℝ) :
    (((-1 / 3) * (s ^ 2)) + ((4 / 3) * s)) = s ^ 1 * ((19 / 16) + (1 / 3) * ((7 / 16) -
      s) ^ 1) := by
  ring

theorem polynomialNonneg29 (s : ℝ) :
    (1 + ((-2 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((4 / 3) * (s ^ 2))) = ((4747 /
      4096) + 3232 * (s - (3 / 8)) ^ 1 * ((7 / 16) - s) ^ 3 + (29752 / 3) * (s - (3 / 8)) ^ 2 *
      ((7 / 16) - s) ^ 2 + 10136 * (s - (3 / 8)) ^ 3 * ((7 / 16) - s) ^ 1 + 3451 * (s - (3 / 8))
      ^ 4) := by
  ring

theorem polynomialNonneg30 (s : ℝ) :
    ((2 * s) + ((-16 / 9) * (s ^ 5)) + ((-4 / 9) * (s ^ 7)) + ((-2 / 3) * (s ^ 2)) +
      ((1 / 3) * (s ^ 3)) + ((1 / 9) * (s ^ 8)) + ((4 / 3) * (s ^ 6)) + ((19 / 9) * (s ^ 4))) =
      s ^ 1 * ((3946451 / 2097152) + (10729792 / 3) * (s - (3 / 8)) ^ 1 * ((7 / 16) - s) ^ 6 +
      (70031392 / 3) * (s - (3 / 8)) ^ 2 * ((7 / 16) - s) ^ 5 + (568177360 / 9) * (s - (3 / 8))
      ^ 3 * ((7 / 16) - s) ^ 4 + (271851608 / 3) * (s - (3 / 8)) ^ 4 * ((7 / 16) - s) ^ 3 +
      72855884 * (s - (3 / 8)) ^ 5 * ((7 / 16) - s) ^ 2 + 31124026 * (s - (3 / 8)) ^ 6 * ((7 /
      16) - s) ^ 1 + 5521727 * (s - (3 / 8)) ^ 7) := by
  ring

end ConwaySoifer.Simplified.CoreLocalPolynomials.Decomposition
