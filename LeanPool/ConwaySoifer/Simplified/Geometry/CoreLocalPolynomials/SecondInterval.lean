/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

/-! Polynomial decompositions on the second interval. -/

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

theorem polynomialPositive5 (s : ℝ) :
    (((1 / 3) * (s ^ 2)) + ((2 / 3) * s)) = s ^ 1 * ((3 / 4) + (1 / 3) * (s - (1 / 4)) ^
      1) := by
  ring

theorem polynomialNonneg11 (s : ℝ) :
    (1 + ((1 / 3) * s) + ((2 / 3) * (s ^ 2))) = ((9 / 8) + (16 / 3) * (s - (1 / 4)) ^ 1
      * ((3 / 8) - s) ^ 1 + 6 * (s - (1 / 4)) ^ 2) := by
  ring

theorem polynomialNonneg12 (s : ℝ) :
    (((2 / 3) * s) + ((4 / 9) * (s ^ 3)) + ((4 / 9) * (s ^ 4)) + ((13 / 9) * (s ^ 2)))
      = s ^ 1 * ((17 / 16) + 112 * (s - (1 / 4)) ^ 1 * ((3 / 8) - s) ^ 2 + (2072 / 9) * (s - (1
      / 4)) ^ 2 * ((3 / 8) - s) ^ 1 + (356 / 3) * (s - (1 / 4)) ^ 3) := by
  ring

theorem polynomialNonneg13 (s : ℝ) :
    (1 + (s ^ 2) + (-1 * s) + ((-1 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4))) = ((3091 /
      4096) + 221 * ((3 / 8) - s) ^ 4 + (1820 / 3) * (s - (1 / 4)) ^ 1 * ((3 / 8) - s) ^ 3 + 550
      * (s - (1 / 4)) ^ 2 * ((3 / 8) - s) ^ 2 + 164 * (s - (1 / 4)) ^ 3 * ((3 / 8) - s) ^ 1) := by
  ring

theorem polynomialNonneg14 (s : ℝ) :
    ((-2 * (s ^ 3)) + (2 * (s ^ 4)) + ((-4 / 3) * (s ^ 5)) + ((-2 / 9) * (s ^ 7)) + ((1
      / 9) * (s ^ 8)) + ((2 / 3) * (s ^ 2)) + ((7 / 9) * (s ^ 6))) = s ^ 2 * ((111395 / 786432)
      + (103837 / 3) * ((3 / 8) - s) ^ 6 + 168186 * (s - (1 / 4)) ^ 1 * ((3 / 8) - s) ^ 5 +
      (2942281 / 9) * (s - (1 / 4)) ^ 2 * ((3 / 8) - s) ^ 4 + (953188 / 3) * (s - (1 / 4)) ^ 3 *
      ((3 / 8) - s) ^ 3 + 154381 * (s - (1 / 4)) ^ 4 * ((3 / 8) - s) ^ 2 + 29998 * (s - (1 / 4))
      ^ 5 * ((3 / 8) - s) ^ 1) := by
  ring

theorem polynomialPositive6 (s : ℝ) :
    (1 + (-3 * s) + ((-5 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((7 / 3) * (s ^ 2))) =
      ((499 / 4096) + 1021 * ((3 / 8) - s) ^ 4 + 2996 * (s - (1 / 4)) ^ 1 * ((3 / 8) - s) ^ 3 +
      (8818 / 3) * (s - (1 / 4)) ^ 2 * ((3 / 8) - s) ^ 2 + 964 * (s - (1 / 4)) ^ 3 * ((3 / 8) - s)
      ^ 1) := by
  ring

theorem polynomialNonneg15 (s : ℝ) :
    (1 + (-1 * s) + (-1 * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((5 / 3) * (s ^ 2))) =
      ((3331 / 4096) + 109 * ((3 / 8) - s) ^ 4 + (796 / 3) * (s - (1 / 4)) ^ 1 * ((3 / 8) - s) ^
      3 + (626 / 3) * (s - (1 / 4)) ^ 2 * ((3 / 8) - s) ^ 2 + 52 * (s - (1 / 4)) ^ 3 * ((3 / 8)
      - s) ^ 1) := by
  ring

theorem polynomialNonneg16 (s : ℝ) :
    ((s ^ 2) + (-4 * (s ^ 5)) + ((-11 / 3) * (s ^ 3)) + ((-2 / 3) * (s ^ 7)) + ((1 / 9)
      * (s ^ 8)) + ((19 / 9) * (s ^ 6)) + ((46 / 9) * (s ^ 4))) = s ^ 2 * ((44545 / 262144) +
      46655 * ((3 / 8) - s) ^ 6 + (668590 / 3) * (s - (1 / 4)) ^ 1 * ((3 / 8) - s) ^ 5 +
      (3833833 / 9) * (s - (1 / 4)) ^ 2 * ((3 / 8) - s) ^ 4 + (3665068 / 9) * (s - (1 / 4)) ^ 3
      * ((3 / 8) - s) ^ 3 + (1752277 / 9) * (s - (1 / 4)) ^ 4 * ((3 / 8) - s) ^ 2 + (111722 / 3)
      * (s - (1 / 4)) ^ 5 * ((3 / 8) - s) ^ 1) := by
  ring

theorem polynomialPositive7 (s : ℝ) :
    (1 + (-2 * s) + ((-5 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((10 / 3) * (s ^ 2))) =
      ((2611 / 4096) + 189 * ((3 / 8) - s) ^ 4 + 436 * (s - (1 / 4)) ^ 1 * ((3 / 8) - s) ^ 3 +
      (946 / 3) * (s - (1 / 4)) ^ 2 * ((3 / 8) - s) ^ 2 + 68 * (s - (1 / 4)) ^ 3 * ((3 / 8) - s) ^
      1) := by
  ring

theorem polynomialNonneg17 (s : ℝ) :
    (1 + (-1 * s) + (3 * (s ^ 2)) + ((-4 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4))) = ((235
      / 256) + (416 / 3) * (s - (1 / 4)) ^ 1 * ((3 / 8) - s) ^ 3 + 552 * (s - (1 / 4)) ^ 2 * ((3
      / 8) - s) ^ 2 + 680 * (s - (1 / 4)) ^ 3 * ((3 / 8) - s) ^ 1 + 267 * (s - (1 / 4)) ^ 4) := by
  ring

theorem polynomialNonneg18 (s : ℝ) :
    ((-7 * (s ^ 3)) + (12 * (s ^ 4)) + ((-26 / 3) * (s ^ 5)) + ((-8 / 9) * (s ^ 7)) +
      ((1 / 9) * (s ^ 8)) + ((11 / 3) * (s ^ 2)) + ((34 / 9) * (s ^ 6))) = s ^ 2 * ((1840691 /
      786432) + (160909 / 3) * ((3 / 8) - s) ^ 6 + (728974 / 3) * (s - (1 / 4)) ^ 1 * ((3 / 8) -
      s) ^ 5 + (3943801 / 9) * (s - (1 / 4)) ^ 2 * ((3 / 8) - s) ^ 4 + 392844 * (s - (1 / 4)) ^
      3 * ((3 / 8) - s) ^ 3 + 174877 * (s - (1 / 4)) ^ 4 * ((3 / 8) - s) ^ 2 + 30878 * (s - (1 /
      4)) ^ 5 * ((3 / 8) - s) ^ 1) := by
  ring

theorem polynomialPositive8 (s : ℝ) :
    (((-1 / 3) * (s ^ 2)) + ((4 / 3) * s)) = s ^ 1 * ((29 / 24) + (1 / 3) * ((3 / 8) - s)
      ^ 1) := by
  ring

theorem polynomialNonneg19 (s : ℝ) :
    (1 + ((-2 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 4)) + ((4 / 3) * (s ^ 2))) = ((275 /
      256) + 288 * (s - (1 / 4)) ^ 1 * ((3 / 8) - s) ^ 3 + (2776 / 3) * (s - (1 / 4)) ^ 2 * ((3
      / 8) - s) ^ 2 + 984 * (s - (1 / 4)) ^ 3 * ((3 / 8) - s) ^ 1 + 347 * (s - (1 / 4)) ^ 4) := by
  ring

theorem polynomialNonneg20 (s : ℝ) :
    ((2 * s) + ((-16 / 9) * (s ^ 5)) + ((-4 / 9) * (s ^ 7)) + ((-2 / 3) * (s ^ 2)) +
      ((1 / 3) * (s ^ 3)) + ((1 / 9) * (s ^ 8)) + ((4 / 3) * (s ^ 6)) + ((19 / 9) * (s ^ 4))) =
      s ^ 1 * ((30955079 / 16515072) + (932168 / 63) * ((3 / 8) - s) ^ 7 + (480008 / 9) * (s -
      (1 / 4)) ^ 1 * ((3 / 8) - s) ^ 6 + (168872 / 3) * (s - (1 / 4)) ^ 2 * ((3 / 8) - s) ^ 5 +
      (32248 / 9) * (s - (1 / 4)) ^ 3 * ((3 / 8) - s) ^ 4 + (156508 / 3) * (s - (1 / 4)) ^ 5 *
      ((3 / 8) - s) ^ 2 + (482822 / 9) * (s - (1 / 4)) ^ 6 * ((3 / 8) - s) ^ 1 + (985781 / 63) *
      (s - (1 / 4)) ^ 7) := by
  ring

end ConwaySoifer.Simplified.CoreLocalPolynomials.Decomposition
