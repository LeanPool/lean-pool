/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.HighRatio.LowerShape.Circuit

/-! # The shifted coefficients of the high-ratio lower-shape circuit -/

@[expose] public section

namespace SmoothedOctagon

/-- The `y`-split of the circuit, one power of `y` at a time. -/
theorem hrl_S_split (t x y : ℝ) :
    hrlS t x (1 + y) = hrlSt0 t x * y ^ (0 : ℕ) + hrlSt1 t x * y ^ (1 : ℕ) + hrlSt2 t x
      * y ^ (2 : ℕ) + hrlSt3 t x * y ^ (3 : ℕ) + hrlSt4 t x * y ^ (4 : ℕ) + hrlSt5 t x
      * y ^ (5 : ℕ) + hrlSt6 t x * y ^ (6 : ℕ) := by
  let scaleA := 4 * hrlVn t x
  let scaleB := 16 * (1 + x) ^ 2 * (17 * x + 76) * (t + x)
  let scaleC := 24 * (1 + x) * (17 * x + 76)
  -- Keep the three circuit factors intact while collecting each coefficient.
  have e0 : hrlSt0 t x =
      scaleA * (2 * hrlA0 t x + 2 * hrlA1 t x + 2 * hrlA2 t x + 2 * hrlA3 t x + 2 * hrlA4 t x)
      - scaleB * (12 * hrlBs0 t x + 12 * hrlBs1 t x + 12 * hrlBs2 t x + 12 * hrlBs3 t x)
      + scaleC * (2 * hrlCs0 t x + 2 * hrlCs1 t x + 2 * hrlCs2 t x + 2 * hrlCs3 t x +
        2 * hrlCs4 t x + 2 * hrlCs5 t x) := by
    simp only [hrlSt0, scaleA, scaleB, scaleC, hrlVn, hrlA0, hrlA1, hrlA2, hrlA3, hrlA4, hrlBs0,
      hrlBs1, hrlBs2, hrlBs3, hrlCs0, hrlCs1, hrlCs2, hrlCs3, hrlCs4, hrlCs5]
    ring
  have e1 : hrlSt1 t x =
      scaleA * (hrlA0 t x + 3 * hrlA1 t x + 5 * hrlA2 t x + 7 * hrlA3 t x + 9 * hrlA4 t x)
      - scaleB * (24 * hrlBs0 t x + 36 * hrlBs1 t x + 48 * hrlBs2 t x + 60 * hrlBs3 t x)
      + scaleC * (hrlCs0 t x + 3 * hrlCs1 t x + 5 * hrlCs2 t x + 7 * hrlCs3 t x +
        9 * hrlCs4 t x + 11 * hrlCs5 t x) := by
    simp only [hrlSt1, scaleA, scaleB, scaleC, hrlVn, hrlA0, hrlA1, hrlA2, hrlA3, hrlA4, hrlBs0,
      hrlBs1, hrlBs2, hrlBs3, hrlCs0, hrlCs1, hrlCs2, hrlCs3, hrlCs4, hrlCs5]
    ring
  have e2 : hrlSt2 t x =
      scaleA * (hrlA1 t x + 4 * hrlA2 t x + 9 * hrlA3 t x + 16 * hrlA4 t x)
      - scaleB * (13 * hrlBs0 t x + 37 * hrlBs1 t x + 73 * hrlBs2 t x + 121 * hrlBs3 t x)
      + scaleC * (hrlCs1 t x + 4 * hrlCs2 t x + 9 * hrlCs3 t x + 16 * hrlCs4 t x +
        25 * hrlCs5 t x) := by
    simp only [hrlSt2, scaleA, scaleB, scaleC, hrlVn, hrlA1, hrlA2, hrlA3, hrlA4, hrlBs0, hrlBs1,
      hrlBs2, hrlBs3, hrlCs1, hrlCs2, hrlCs3, hrlCs4, hrlCs5]
    ring
  have e3 : hrlSt3 t x =
      scaleA * (hrlA2 t x + 5 * hrlA3 t x + 14 * hrlA4 t x)
      - scaleB * (hrlBs0 t x + 14 * hrlBs1 t x + 51 * hrlBs2 t x + 124 * hrlBs3 t x)
      + scaleC * (hrlCs2 t x + 5 * hrlCs3 t x + 14 * hrlCs4 t x + 30 * hrlCs5 t x) := by
    simp only [hrlSt3, scaleA, scaleB, scaleC, hrlVn, hrlA2, hrlA3, hrlA4, hrlBs0, hrlBs1, hrlBs2,
      hrlBs3, hrlCs2, hrlCs3, hrlCs4, hrlCs5]
    ring
  have e4 : hrlSt4 t x =
      scaleA * (hrlA3 t x + 6 * hrlA4 t x)
      - scaleB * (hrlBs1 t x + 15 * hrlBs2 t x + 66 * hrlBs3 t x)
      + scaleC * (hrlCs3 t x + 6 * hrlCs4 t x + 20 * hrlCs5 t x) := by
    simp only [hrlSt4, scaleA, scaleB, scaleC, hrlVn, hrlA3, hrlA4, hrlBs1, hrlBs2, hrlBs3,
      hrlCs3, hrlCs4, hrlCs5]
    ring
  have e5 : hrlSt5 t x =
      scaleA * hrlA4 t x
      - scaleB * (hrlBs2 t x + 16 * hrlBs3 t x)
      + scaleC * (hrlCs4 t x + 7 * hrlCs5 t x) := by
    simp only [hrlSt5, scaleA, scaleB, scaleC, hrlVn, hrlA4, hrlBs2, hrlBs3, hrlCs4, hrlCs5]
    ring
  have e6 : hrlSt6 t x =
      -scaleB * (hrlBs3 t x)
      + scaleC * (hrlCs5 t x) := by
    simp only [hrlSt6, scaleB, scaleC, hrlBs3, hrlCs5]
    ring
  have collected : hrlS t x (1 + y) =
      scaleA * ((2 + y) * (hrlA0 t x + hrlA1 t x * (1 + y) + hrlA2 t x * (1 + y) ^ 2 +
        hrlA3 t x * (1 + y) ^ 3 + hrlA4 t x * (1 + y) ^ 4)) -
      scaleB * ((1 + y) * ((1 + y) ^ 2 + 10 * (1 + y) + 1) *
        (hrlBs0 t x + hrlBs1 t x * (1 + y) + hrlBs2 t x * (1 + y) ^ 2 +
          hrlBs3 t x * (1 + y) ^ 3)) +
      scaleC * ((2 + y) * (hrlCs0 t x + hrlCs1 t x * (1 + y) + hrlCs2 t x * (1 + y) ^ 2 +
        hrlCs3 t x * (1 + y) ^ 3 + hrlCs4 t x * (1 + y) ^ 4 + hrlCs5 t x * (1 + y) ^ 5)) := by
    unfold hrlS
    dsimp only [scaleA, scaleB, scaleC]
    ring
  rw [collected, e0, e1, e2, e3, e4, e5, e6]
  ring

end SmoothedOctagon
