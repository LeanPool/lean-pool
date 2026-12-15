/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.CentralFace.Ratio.Defs

/-! # Negativity of the second cleared numerator in the central x comparison -/

@[expose] public section

namespace SmoothedOctagon

/-- **`N₁ < 0`** (cleared form): `aB²K³R₁(U, V) < 0`. -/
theorem urcx_N1_neg {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    urcxN1 a (urcxl a) (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a)
      (urcxDx x a) (urcxU x a) (urcxV a) < 0 := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxN1 urcxPa urcxP1 urcxP2 urcxG1 urcxC1 urcxH0 urcxH1 urcxE0 urcxE1
    urcxDx urcxU urcxV urcxl urcK urcbp ssDg
  linarith only [hAA 10 3 (by norm_num), hAA 10 2 (by norm_num), hm 10 1, hXX 10 0 (by norm_num),
    hAA 9 5 (by norm_num), hm 9 4, hAA 9 3 (by norm_num), hm 9 2, hm 9 1, hXX 9 0 (by norm_num),
    hAA 8 6 (by norm_num), hAA 8 5 (by norm_num), hm 8 4, hAA 8 3 (by norm_num), hm 8 2,
    hXX 8 1 (by norm_num), hXX 8 0 (by norm_num), hAA 7 7 (by norm_num), hAA 7 6 (by norm_num),
    hAA 7 5 (by norm_num), hm 7 4, hAA 7 3 (by norm_num), hm 7 2, hXX 7 1 (by norm_num), hm 7 0,
    hAA 6 8 (by norm_num), hAA 6 7 (by norm_num), hAA 6 6 (by norm_num), hAA 6 5 (by norm_num),
    hm 6 4, hAA 6 3 (by norm_num), hm 6 2, hXX 6 1 (by norm_num), hm 6 0, hm 5 9,
    hAA 5 8 (by norm_num), hAA 5 7 (by norm_num), hm 5 6, hm 5 5, hAA 5 4 (by norm_num),
    hAA 5 3 (by norm_num), hm 5 2, hXX 5 1 (by norm_num), hm 5 0, hm 4 10, hm 4 9,
    hAA 4 8 (by norm_num), hAA 4 7 (by norm_num), hm 4 6, hm 4 5, hAA 4 4 (by norm_num), hm 4 3,
    hm 4 2, hXX 4 1 (by norm_num), hm 4 0, hm 3 10, hm 3 9, hm 3 8, hAA 3 7 (by norm_num), hm 3 6,
    hAA 3 5 (by norm_num), hAA 3 4 (by norm_num), hm 3 3, hAA 3 2 (by norm_num),
    hXX 3 1 (by norm_num), hm 3 0, hm 2 10, hm 2 9, hm 2 8, hAA 2 7 (by norm_num), hm 2 6,
    hAA 2 5 (by norm_num), hm 2 4, hm 2 3, hAA 2 2 (by norm_num), hXX 2 1 (by norm_num), hm 1 10,
    hm 1 9, hm 1 8, hAA 1 7 (by norm_num), hm 1 6, hAA 1 5 (by norm_num), hm 1 4,
    hAA 1 3 (by norm_num), hAA 1 2 (by norm_num), hm 0 10, hm 0 9, hAA 0 8 (by norm_num),
    hAA 0 7 (by norm_num), hm 0 6, hAA 0 5 (by norm_num), hm 0 4, hAA 0 3 (by norm_num), hX, hA,
    hX', hA', mul_nonneg hX hA, mul_nonneg hX hX, mul_nonneg hA hA,
    mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

end SmoothedOctagon
