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

namespace ConwaySoifer.Simplified.BridgeLocalPolynomials.Decomposition

theorem polynomialPositive6 (s : ℝ) :
    (((1 / 3) * (s ^ 2)) + ((5 / 3) * s)) = s ^ 1 * ((31 / 18) + (1 / 3) * (s - (1 / 6))
      ^ 1) := by
  ring

theorem polynomialNonneg13 (s : ℝ) :
    (1 + ((-2 / 3) * (s ^ 2)) + ((2 / 3) * s)) = ((59 / 54) + (32 / 3) * (s - (1 / 6))
      ^ 1 * ((5 / 24) - s) ^ 1 + 10 * (s - (1 / 6)) ^ 2) := by
  ring

theorem polynomialNonneg14 (s : ℝ) :
    (((-8 / 9) * (s ^ 2)) + ((-8 / 9) * (s ^ 3)) + ((4 / 3) * s) + ((4 / 9) * (s ^ 4)))
      = s ^ 1 * ((34637 / 31104) + (6092 / 9) * ((5 / 24) - s) ^ 3 + (4108 / 3) * (s - (1 / 6))
      ^ 1 * ((5 / 24) - s) ^ 2 + 692 * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialNonneg15 (s : ℝ) :
    (1 + ((-2 / 3) * s) + ((1 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 3)) + ((5 / 3) * (s ^
      2))) = ((3647 / 3888) + (512 / 3) * ((5 / 24) - s) ^ 4 + 160 * (s - (1 / 6)) ^ 2 * ((5 /
      24) - s) ^ 2 + 1024 * (s - (1 / 6)) ^ 3 * ((5 / 24) - s) ^ 1 + (2081 / 3) * (s - (1 / 6))
      ^ 4) := by
  ring

theorem polynomialNonneg16 (s : ℝ) :
    (((-20 / 9) * (s ^ 3)) + ((-1 / 3) * s) + ((1 / 9) * (s ^ 8)) + ((4 / 9) * (s ^ 7))
      + ((14 / 9) * (s ^ 6)) + ((16 / 9) * (s ^ 5)) + ((20 / 9) * (s ^ 4)) + ((22 / 9) * (s ^
      2))) = s ^ 1 * ((61009 / 2519424) + (3316314112 / 9) * (s - (1 / 6)) ^ 1 * ((5 / 24) - s)
      ^ 6 + 2205004800 * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 5 + (49492100864 / 9) * (s - (1 /
      6)) ^ 3 * ((5 / 24) - s) ^ 4 + (21948220480 / 3) * (s - (1 / 6)) ^ 4 * ((5 / 24) - s) ^ 3
      + (16429036720 / 3) * (s - (1 / 6)) ^ 5 * ((5 / 24) - s) ^ 2 + 2186812028 * (s - (1 / 6))
      ^ 6 * ((5 / 24) - s) ^ 1 + (3275487757 / 9) * (s - (1 / 6)) ^ 7) := by
  ring

theorem polynomialPositive7 (s : ℝ) :
    (s + ((-7 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4))) = s ^ 1 *
      ((11381 / 20736) + (3478 / 3) * ((5 / 24) - s) ^ 3 + 2294 * (s - (1 / 6)) ^ 1 * ((5 / 24) -
      s) ^ 2 + 1134 * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialNonneg17 (s : ℝ) :
    (1 + ((-1 / 3) * s) + ((1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4)) + ((4 / 3) * (s ^
      3))) = ((29807 / 31104) + (2080 / 3) * ((5 / 24) - s) ^ 4 + 1408 * (s - (1 / 6)) ^ 1 * ((5
      / 24) - s) ^ 3 + 704 * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 2 + (34 / 3) * (s - (1 / 6)) ^
      4) := by
  ring

theorem polynomialNonneg18 (s : ℝ) :
    (((-5 / 9) * (s ^ 2)) + ((1 / 3) * s) + ((2 / 9) * (s ^ 4)) + ((4 / 9) * (s ^ 5)) +
      ((4 / 9) * (s ^ 8)) + ((10 / 9) * (s ^ 3)) + ((16 / 9) * (s ^ 7)) + ((20 / 9) * (s ^ 6)))
      = s ^ 1 * ((2783078093 / 10319560704) + (149120204 / 9) * ((5 / 24) - s) ^ 7 + 87618036 *
      (s - (1 / 6)) ^ 1 * ((5 / 24) - s) ^ 6 + (567226772 / 3) * (s - (1 / 6)) ^ 2 * ((5 / 24) -
      s) ^ 5 + (634364236 / 3) * (s - (1 / 6)) ^ 3 * ((5 / 24) - s) ^ 4 + (1147993828 / 9) * (s
      - (1 / 6)) ^ 4 * ((5 / 24) - s) ^ 3 + 38371100 * (s - (1 / 6)) ^ 5 * ((5 / 24) - s) ^ 2 +
      (38200580 / 9) * (s - (1 / 6)) ^ 6 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialNonneg19 (s : ℝ) :
    (s + ((-4 / 3) * (s ^ 3)) + ((-1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4))) = s ^ 1 *
      ((18221 / 20736) + (1318 / 3) * ((5 / 24) - s) ^ 3 + 902 * (s - (1 / 6)) ^ 1 * ((5 / 24) -
      s) ^ 2 + 462 * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialNonneg20 (s : ℝ) :
    (((-32 / 9) * (s ^ 4)) + ((-16 / 9) * (s ^ 7)) + ((4 / 3) * (s ^ 3)) + ((4 / 3) *
      (s ^ 6)) + ((4 / 9) * (s ^ 8)) + ((20 / 9) * (s ^ 5))) = s ^ 3 * ((12503957 / 17915904) +
      (7840172 / 9) * ((5 / 24) - s) ^ 5 + (10344820 / 3) * (s - (1 / 6)) ^ 1 * ((5 / 24) - s) ^
      4 + (46061240 / 9) * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 3 + (10126696 / 3) * (s - (1 /
      6)) ^ 3 * ((5 / 24) - s) ^ 2 + (7513132 / 9) * (s - (1 / 6)) ^ 4 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialPositive8 (s : ℝ) :
    (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4)) + ((8 / 3) * (s ^ 2))) = s ^ 2 * ((1729
      / 864) + 74 * ((5 / 24) - s) ^ 2 + (220 / 3) * (s - (1 / 6)) ^ 1 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialNonneg21 (s : ℝ) :
    (s + ((-8 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 2)) + ((4 / 3) * (s ^ 4))) = s ^ 1 *
      ((10013 / 10368) + (908 / 3) * ((5 / 24) - s) ^ 3 + 652 * (s - (1 / 6)) ^ 1 * ((5 / 24) -
      s) ^ 2 + 348 * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialNonneg22 (s : ℝ) :
    ((8 * (s ^ 6)) + ((-64 / 9) * (s ^ 7)) + ((-56 / 9) * (s ^ 4)) + ((8 / 3) * (s ^
      3)) + ((8 / 9) * (s ^ 5)) + ((16 / 9) * (s ^ 8))) = s ^ 3 * ((6577781 / 4478976) +
      (15587504 / 9) * ((5 / 24) - s) ^ 5 + (20620240 / 3) * (s - (1 / 6)) ^ 1 * ((5 / 24) - s)
      ^ 4 + (92038880 / 9) * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 3 + (20282272 / 3) * (s - (1 /
      6)) ^ 3 * ((5 / 24) - s) ^ 2 + (15081136 / 9) * (s - (1 / 6)) ^ 4 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialNonneg23 (s : ℝ) :
    (1 + (-1 * s) + (3 * (s ^ 2))) = ((11 / 12) + 3 * (s - (1 / 6)) ^ 2) := by
  ring

theorem polynomialNonneg24 (s : ℝ) :
    (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 2)) + ((26 / 3) * (s ^ 4))) = s ^ 2 * ((37
      / 108) + (16 / 3) * ((5 / 24) - s) ^ 2 + (10 / 3) * (s - (1 / 6)) ^ 2) := by
  ring

theorem polynomialPositive9 (s : ℝ) :
    ((-2 * (s ^ 2)) + (2 * (s ^ 3)) + ((-1 / 3) * (s ^ 4)) + ((1 / 3) * s)) = s ^ 1 *
      ((19 / 41472) + (2221 / 3) * ((5 / 24) - s) ^ 3 + 1437 * (s - (1 / 6)) ^ 1 * ((5 / 24) - s)
      ^ 2 + 697 * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialNonneg25 (s : ℝ) :
    ((-1 * (s ^ 2)) + ((1 / 3) * (s ^ 4)) + ((2 / 3) * s)) = s ^ 1 * ((19133 / 41472) +
      (1667 / 3) * ((5 / 24) - s) ^ 3 + 1107 * (s - (1 / 6)) ^ 1 * ((5 / 24) - s) ^ 2 + 551 * (s
      - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialNonneg26 (s : ℝ) :
    (((-2 / 3) * (s ^ 3)) + ((-2 / 3) * (s ^ 6)) + ((1 / 9) * (s ^ 2)) + ((1 / 9) * (s
      ^ 8)) + ((2 / 3) * (s ^ 4)) + ((4 / 9) * (s ^ 5))) = s ^ 2 * ((6758281 / 1719926784) +
      3083391 * ((5 / 24) - s) ^ 6 + (45476078 / 3) * (s - (1 / 6)) ^ 1 * ((5 / 24) - s) ^ 5 +
      29801073 * (s - (1 / 6)) ^ 2 * ((5 / 24) - s) ^ 4 + (263567948 / 9) * (s - (1 / 6)) ^ 3 *
      ((5 / 24) - s) ^ 3 + 14385249 * (s - (1 / 6)) ^ 4 * ((5 / 24) - s) ^ 2 + (8477078 / 3) *
      (s - (1 / 6)) ^ 5 * ((5 / 24) - s) ^ 1) := by
  ring

theorem polynomialPositive10 (s : ℝ) :
    (((-1 / 3) * (s ^ 2)) + ((1 / 3) * s)) = s ^ 1 * ((19 / 72) + (1 / 3) * ((5 / 24) -
      s) ^ 1) := by
  ring

end ConwaySoifer.Simplified.BridgeLocalPolynomials.Decomposition
