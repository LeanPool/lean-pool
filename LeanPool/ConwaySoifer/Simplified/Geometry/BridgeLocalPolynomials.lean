/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.NormNum.Inv  -- shake: keep for positivity on rational coefficients
import LeanPool.ConwaySoifer.Simplified.Geometry.BridgeLocalPolynomials.FirstInterval
import LeanPool.ConwaySoifer.Simplified.Geometry.BridgeLocalPolynomials.SecondInterval
import LeanPool.ConwaySoifer.Simplified.Geometry.BridgeLocalPolynomials.ThirdInterval
import LeanPool.ConwaySoifer.Simplified.Geometry.BridgeLocalPolynomials.FourthInterval

/-! Scalar polynomial bounds used by the BridgeLocal support fan. -/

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

namespace ConwaySoifer.Simplified.BridgeLocalPolynomials

theorem polynomialPositive1 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) < (((2 / 3) * (s ^ 2)) + ((4 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive1 s]
  positivity

theorem polynomialNonneg1 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ (1 + ((-2 / 3) * (s ^ 2)) + ((2 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg1 s]
  positivity

theorem polynomialNonneg2 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ (((-8 / 9) * (s ^ 2)) + ((-8 / 9) * (s ^ 3)) + ((4 / 3) * s) + ((4 / 9) * (s
      ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg2 s]
  positivity

theorem polynomialNonneg3 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ (1 + (s ^ 2) + (-1 * s) + (2 * (s ^ 3))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg3 s]
  positivity

theorem polynomialNonneg4 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ ((4 * (s ^ 5)) + (4 * (s ^ 6)) + ((-10 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 2))
      + ((2 / 3) * (s ^ 3))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg4 s]
  positivity

theorem polynomialPositive2 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) < (s + ((-8 / 3) * (s ^ 2)) + ((1 / 3) * (s ^ 4)) + ((4 / 3) * (s ^ 3))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive2 s]
  positivity

theorem polynomialNonneg5 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ (s + ((-4 / 3) * (s ^ 3)) + ((-1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg5 s]
  positivity

theorem polynomialNonneg6 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ (((-32 / 9) * (s ^ 4)) + ((-16 / 9) * (s ^ 7)) + ((4 / 3) * (s ^ 3)) + ((4 /
      3) * (s ^ 6)) + ((4 / 9) * (s ^ 8)) + ((20 / 9) * (s ^ 5))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg6 s]
  positivity

theorem polynomialPositive3 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) < (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4)) + ((8 / 3) * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive3 s]
  positivity

theorem polynomialNonneg7 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ (s + ((-8 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 2)) + ((4 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg7 s]
  positivity

theorem polynomialNonneg8 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ ((8 * (s ^ 6)) + ((-64 / 9) * (s ^ 7)) + ((-56 / 9) * (s ^ 4)) + ((8 / 3) *
      (s ^ 3)) + ((8 / 9) * (s ^ 5)) + ((16 / 9) * (s ^ 8))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg8 s]
  positivity

theorem polynomialNonneg9 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ (1 + (-1 * s) + (3 * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg9 s]
  positivity

theorem polynomialNonneg10 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 2)) + ((26 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg10 s]
  positivity

theorem polynomialPositive4 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) < ((-2 * (s ^ 2)) + (2 * (s ^ 3)) + ((-1 / 3) * (s ^ 4)) + ((1 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive4 s]
  positivity

theorem polynomialNonneg11 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ ((-1 * (s ^ 2)) + ((1 / 3) * (s ^ 4)) + ((2 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg11 s]
  positivity

theorem polynomialNonneg12 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) ≤ (((-2 / 3) * (s ^ 3)) + ((-2 / 3) * (s ^ 6)) + ((1 / 9) * (s ^ 2)) + ((1 /
      9) * (s ^ 8)) + ((2 / 3) * (s ^ 4)) + ((4 / 9) * (s ^ 5))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg12 s]
  positivity

theorem polynomialPositive5 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - 0 ∧ 0 ≤ (1 / 6) - s) :
    (0 : ℝ) < (((-1 / 3) * (s ^ 2)) + ((1 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive5 s]
  positivity

theorem polynomialPositive6 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) < (((1 / 3) * (s ^ 2)) + ((5 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive6 s]
  positivity

theorem polynomialNonneg13 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (1 + ((-2 / 3) * (s ^ 2)) + ((2 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg13 s]
  positivity

theorem polynomialNonneg14 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (((-8 / 9) * (s ^ 2)) + ((-8 / 9) * (s ^ 3)) + ((4 / 3) * s) + ((4 / 9) * (s
      ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg14 s]
  positivity

theorem polynomialNonneg15 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (1 + ((-2 / 3) * s) + ((1 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 3)) + ((5 / 3) *
      (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg15 s]
  positivity

theorem polynomialNonneg16 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (((-20 / 9) * (s ^ 3)) + ((-1 / 3) * s) + ((1 / 9) * (s ^ 8)) + ((4 / 9) *
      (s ^ 7)) + ((14 / 9) * (s ^ 6)) + ((16 / 9) * (s ^ 5)) + ((20 / 9) * (s ^ 4)) + ((22 / 9) * (s
      ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg16 s]
  positivity

theorem polynomialPositive7 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) < (s + ((-7 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive7 s]
  positivity

theorem polynomialNonneg17 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (1 + ((-1 / 3) * s) + ((1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4)) + ((4 / 3) *
      (s ^ 3))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg17 s]
  positivity

theorem polynomialNonneg18 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (((-5 / 9) * (s ^ 2)) + ((1 / 3) * s) + ((2 / 9) * (s ^ 4)) + ((4 / 9) * (s
      ^ 5)) + ((4 / 9) * (s ^ 8)) + ((10 / 9) * (s ^ 3)) + ((16 / 9) * (s ^ 7)) + ((20 / 9) * (s ^
      6))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg18 s]
  positivity

theorem polynomialNonneg19 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (s + ((-4 / 3) * (s ^ 3)) + ((-1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg19 s]
  positivity

theorem polynomialNonneg20 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (((-32 / 9) * (s ^ 4)) + ((-16 / 9) * (s ^ 7)) + ((4 / 3) * (s ^ 3)) + ((4 /
      3) * (s ^ 6)) + ((4 / 9) * (s ^ 8)) + ((20 / 9) * (s ^ 5))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg20 s]
  positivity

theorem polynomialPositive8 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) < (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4)) + ((8 / 3) * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive8 s]
  positivity

theorem polynomialNonneg21 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (s + ((-8 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 2)) + ((4 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg21 s]
  positivity

theorem polynomialNonneg22 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ ((8 * (s ^ 6)) + ((-64 / 9) * (s ^ 7)) + ((-56 / 9) * (s ^ 4)) + ((8 / 3) *
      (s ^ 3)) + ((8 / 9) * (s ^ 5)) + ((16 / 9) * (s ^ 8))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg22 s]
  positivity

theorem polynomialNonneg23 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (1 + (-1 * s) + (3 * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg23 s]
  positivity

theorem polynomialNonneg24 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 2)) + ((26 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg24 s]
  positivity

theorem polynomialPositive9 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) < ((-2 * (s ^ 2)) + (2 * (s ^ 3)) + ((-1 / 3) * (s ^ 4)) + ((1 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive9 s]
  positivity

theorem polynomialNonneg25 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ ((-1 * (s ^ 2)) + ((1 / 3) * (s ^ 4)) + ((2 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg25 s]
  positivity

theorem polynomialNonneg26 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) ≤ (((-2 / 3) * (s ^ 3)) + ((-2 / 3) * (s ^ 6)) + ((1 / 9) * (s ^ 2)) + ((1 /
      9) * (s ^ 8)) + ((2 / 3) * (s ^ 4)) + ((4 / 9) * (s ^ 5))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg26 s]
  positivity

theorem polynomialPositive10 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 6) ∧ 0 ≤ (5 / 24) - s) :
    (0 : ℝ) < (((-1 / 3) * (s ^ 2)) + ((1 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive10 s]
  positivity

theorem polynomialPositive11 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) < (((1 / 3) * (s ^ 2)) + ((5 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive11 s]
  positivity

theorem polynomialNonneg27 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (1 + ((-2 / 3) * (s ^ 2)) + ((2 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg27 s]
  positivity

theorem polynomialNonneg28 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (((-8 / 9) * (s ^ 2)) + ((-8 / 9) * (s ^ 3)) + ((4 / 3) * s) + ((4 / 9) * (s
      ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg28 s]
  positivity

theorem polynomialNonneg29 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (1 + ((-2 / 3) * s) + ((1 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 3)) + ((5 / 3) *
      (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg29 s]
  positivity

theorem polynomialNonneg30 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (((-20 / 9) * (s ^ 3)) + ((-1 / 3) * s) + ((1 / 9) * (s ^ 8)) + ((4 / 9) *
      (s ^ 7)) + ((14 / 9) * (s ^ 6)) + ((16 / 9) * (s ^ 5)) + ((20 / 9) * (s ^ 4)) + ((22 / 9) * (s
      ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg30 s]
  positivity

theorem polynomialPositive12 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) < (s + ((-7 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive12 s]
  positivity

theorem polynomialNonneg31 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (1 + ((-1 / 3) * s) + ((1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4)) + ((4 / 3) *
      (s ^ 3))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg31 s]
  positivity

theorem polynomialNonneg32 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (((-5 / 9) * (s ^ 2)) + ((1 / 3) * s) + ((2 / 9) * (s ^ 4)) + ((4 / 9) * (s
      ^ 5)) + ((4 / 9) * (s ^ 8)) + ((10 / 9) * (s ^ 3)) + ((16 / 9) * (s ^ 7)) + ((20 / 9) * (s ^
      6))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg32 s]
  positivity

theorem polynomialNonneg33 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (s + ((-4 / 3) * (s ^ 3)) + ((-1 / 3) * (s ^ 2)) + ((2 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg33 s]
  positivity

theorem polynomialNonneg34 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (((-32 / 9) * (s ^ 4)) + ((-16 / 9) * (s ^ 7)) + ((4 / 3) * (s ^ 3)) + ((4 /
      3) * (s ^ 6)) + ((4 / 9) * (s ^ 8)) + ((20 / 9) * (s ^ 5))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg34 s]
  positivity

theorem polynomialPositive13 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) < (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 4)) + ((8 / 3) * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive13 s]
  positivity

theorem polynomialNonneg35 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (s + ((-8 / 3) * (s ^ 3)) + ((1 / 3) * (s ^ 2)) + ((4 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg35 s]
  positivity

theorem polynomialNonneg36 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ ((8 * (s ^ 6)) + ((-64 / 9) * (s ^ 7)) + ((-56 / 9) * (s ^ 4)) + ((8 / 3) *
      (s ^ 3)) + ((8 / 9) * (s ^ 5)) + ((16 / 9) * (s ^ 8))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg36 s]
  positivity

theorem polynomialNonneg37 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (1 + (-1 * s) + (3 * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg37 s]
  positivity

theorem polynomialNonneg38 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 2)) + ((26 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg38 s]
  positivity

theorem polynomialPositive14 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) < (1 + ((-7 / 3) * s) + ((1 / 3) * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive14 s]
  positivity

theorem polynomialNonneg39 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (1 + (-2 * (s ^ 3)) + (5 * (s ^ 2)) + ((-4 / 3) * s) + ((1 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg39 s]
  positivity

theorem polynomialNonneg40 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (5 / 24) ∧ 0 ≤ (1 / 4) - s) :
    (0 : ℝ) ≤ (((-188 / 9) * (s ^ 5)) + ((-44 / 3) * (s ^ 3)) + ((-4 / 3) * (s ^ 7)) +
      ((-2 / 3) * s) + ((1 / 9) * (s ^ 8)) + ((22 / 3) * (s ^ 6)) + ((49 / 9) * (s ^ 2)) + ((92 / 3)
      * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg40 s]
  positivity

theorem polynomialPositive15 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) < (((2 / 3) * (s ^ 2)) + ((4 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive15 s]
  positivity

theorem polynomialNonneg41 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ (1 + ((-2 / 3) * (s ^ 2)) + ((2 / 3) * s)) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg41 s]
  positivity

theorem polynomialNonneg42 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ (((-8 / 9) * (s ^ 2)) + ((-8 / 9) * (s ^ 3)) + ((4 / 3) * s) + ((4 / 9) * (s
      ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg42 s]
  positivity

theorem polynomialNonneg43 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ (1 + (s ^ 2) + (-1 * s) + (2 * (s ^ 3))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg43 s]
  positivity

theorem polynomialNonneg44 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ ((4 * (s ^ 5)) + (4 * (s ^ 6)) + ((-10 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 2))
      + ((2 / 3) * (s ^ 3))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg44 s]
  positivity

theorem polynomialPositive16 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) < (1 + ((-4 / 3) * s) + ((-1 / 3) * (s ^ 4)) + ((4 / 3) * (s ^ 3)) + ((7 / 3) *
      (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive16 s]
  positivity

theorem polynomialNonneg45 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ (1 + ((-5 / 3) * s) + ((-2 / 3) * (s ^ 4)) + ((2 / 3) * (s ^ 3)) + ((11 / 3)
      * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg45 s]
  positivity

theorem polynomialNonneg46 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ (((-110 / 9) * (s ^ 3)) + ((-40 / 9) * (s ^ 6)) + ((-8 / 9) * (s ^ 7)) +
      ((-4 / 3) * s) + ((4 / 9) * (s ^ 8)) + ((64 / 9) * (s ^ 5)) + ((70 / 9) * (s ^ 2)) + ((86 / 9)
      * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg46 s]
  positivity

theorem polynomialNonneg47 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ (1 + (-1 * s) + (3 * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg47 s]
  positivity

theorem polynomialNonneg48 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ (((-10 / 3) * (s ^ 3)) + ((2 / 3) * (s ^ 2)) + ((26 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg48 s]
  positivity

theorem polynomialPositive17 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) < (1 + ((-7 / 3) * s) + ((1 / 3) * (s ^ 2))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialPositive17 s]
  positivity

theorem polynomialNonneg49 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ (1 + (-2 * (s ^ 3)) + (5 * (s ^ 2)) + ((-4 / 3) * s) + ((1 / 3) * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg49 s]
  positivity

theorem polynomialNonneg50 {s : ℝ}
    (conditions : 0 < s ∧ 0 ≤ s - (1 / 4) ∧ 0 ≤ (1 / 3) - s) :
    (0 : ℝ) ≤ (((-188 / 9) * (s ^ 5)) + ((-44 / 3) * (s ^ 3)) + ((-4 / 3) * (s ^ 7)) +
      ((-2 / 3) * s) + ((1 / 9) * (s ^ 8)) + ((22 / 3) * (s ^ 6)) + ((49 / 9) * (s ^ 2)) + ((92 / 3)
      * (s ^ 4))) := by
  obtain ⟨hs0, hl, hh⟩ := conditions
  rw [Decomposition.polynomialNonneg50 s]
  positivity

end ConwaySoifer.Simplified.BridgeLocalPolynomials
