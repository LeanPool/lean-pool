/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.CentralFace.Ratio.Defs

/-!
# Signs of the incoming coefficients in the central x comparison

The box bounds apply to the cleared coefficients of both tests and to the numerator of `T_x`.
-/

@[expose] public section

namespace SmoothedOctagon

open Real Set

/-- `C > 0` for the first test (cleared form). -/
theorem urcx_Mv0_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxMv0 a (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxMv0 urcxG0 urcK urcbp ssDg
  linarith only [hm 7 2, hXX 7 1 (by norm_num), hm 7 0, hAA 6 4 (by norm_num), hm 6 3, hm 6 2,
    hXX 6 1 (by norm_num), hm 6 0, hAA 5 5 (by norm_num), hAA 5 4 (by norm_num), hm 5 3,
    hAA 5 2 (by norm_num), hXX 5 1 (by norm_num), hm 5 0, hm 4 6, hAA 4 5 (by norm_num), hm 4 4,
    hm 4 3, hAA 4 2 (by norm_num), hXX 4 1 (by norm_num), hm 4 0, hm 3 7, hm 3 6,
    hAA 3 5 (by norm_num), hm 3 4, hm 3 3, hAA 3 2 (by norm_num), hXX 3 1 (by norm_num), hm 3 0,
    hm 2 7, hAA 2 6 (by norm_num), hAA 2 5 (by norm_num), hm 2 4, hAA 2 3 (by norm_num),
    hAA 2 2 (by norm_num), hXX 2 1 (by norm_num), hm 1 7, hAA 1 6 (by norm_num),
    hAA 1 5 (by norm_num), hm 1 4, hAA 1 3 (by norm_num), hAA 1 2 (by norm_num), hm 0 7,
    hAA 0 6 (by norm_num), hm 0 5, hm 0 4, hAA 0 3 (by norm_num), hX, hA, hX', hA',
    mul_nonneg hX hA, mul_nonneg hX hX, mul_nonneg hA hA, mul_nonneg hX (sub_nonneg.2 hA'),
    mul_nonneg hA (sub_nonneg.2 hA'), mul_nonneg hX (sub_nonneg.2 hX'),
    mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- `C_x > 0` for the first test (cleared form). -/
theorem urcx_Mu0_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxMu0 a (urcxl a) (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a)
      (urcxDx x a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxMu0 urcxG0 urcxC0 urcxDx urcxl urcK urcbp ssDg
  linarith only [hm 8 2, hXX 8 1 (by norm_num), hm 8 0, hm 7 2, hXX 7 1 (by norm_num),
    hm 7 0, hm 6 5,
    hm 6 4, hAA 6 3 (by norm_num), hm 6 2, hXX 6 1 (by norm_num), hm 6 0, hAA 5 6 (by norm_num),
    hm 5 5, hAA 5 4 (by norm_num), hAA 5 3 (by norm_num), hm 5 2, hXX 5 1 (by norm_num), hm 5 0,
    hAA 4 7 (by norm_num), hAA 4 6 (by norm_num), hm 4 5, hAA 4 4 (by norm_num),
    hAA 4 3 (by norm_num), hm 4 2, hXX 4 1 (by norm_num), hm 4 0, hm 3 8, hAA 3 7 (by norm_num),
    hm 3 6, hm 3 5, hAA 3 4 (by norm_num), hm 3 3, hm 3 2, hXX 3 1 (by norm_num), hm 3 0, hm 2 9,
    hm 2 8, hAA 2 7 (by norm_num), hm 2 6, hAA 2 5 (by norm_num), hAA 2 4 (by norm_num), hm 2 3,
    hm 2 2, hXX 2 1 (by norm_num), hm 1 9, hAA 1 8 (by norm_num), hAA 1 7 (by norm_num), hm 1 6,
    hAA 1 5 (by norm_num), hAA 1 4 (by norm_num), hm 1 3, hAA 1 2 (by norm_num), hm 0 9,
    hAA 0 8 (by norm_num), hAA 0 7 (by norm_num), hm 0 6, hAA 0 5 (by norm_num), hm 0 4, hm 0 3, hX,
    hA, hX', hA', mul_nonneg hX hA, mul_nonneg hX hX, mul_nonneg hA hA,
    mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- `C > 0` for the second test (cleared form). -/
theorem urcx_Mv1_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxMv1 a (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxMv1 urcxG1 urcK urcbp ssDg
  linarith only [hXX 7 1 (by norm_num), hm 7 0, hAA 6 3 (by norm_num), hm 6 2,
    hXX 6 1 (by norm_num),
    hm 6 0, hAA 5 4 (by norm_num), hAA 5 3 (by norm_num), hm 5 2, hXX 5 1 (by norm_num), hm 5 0,
    hm 4 5, hAA 4 4 (by norm_num), hAA 4 3 (by norm_num), hm 4 2, hXX 4 1 (by norm_num), hm 4 0,
    hm 3 6, hm 3 5, hAA 3 4 (by norm_num), hm 3 3, hm 3 2, hXX 3 1 (by norm_num), hm 3 0, hm 2 6,
    hm 2 5, hAA 2 4 (by norm_num), hm 2 3, hm 2 2, hXX 2 1 (by norm_num), hm 1 6,
    hAA 1 5 (by norm_num), hAA 1 4 (by norm_num), hm 1 3, hm 1 2, hm 0 6, hAA 0 5 (by norm_num),
    hm 0 4, hAA 0 3 (by norm_num), hX, hA, hX', hA', mul_nonneg hX hA, mul_nonneg hX hX,
    mul_nonneg hA hA, mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- `C_x > 0` for the second test (cleared form). -/
theorem urcx_Mu1_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxMu1 a (urcxl a) (1 + x) (urcK x a) (a + urcbp x a) (ssDg x (urcbp x a) a)
      (urcxDx x a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxMu1 urcxG1 urcxC1 urcxDx urcxl urcK urcbp ssDg
  linarith only [hm 9 2, hXX 9 1 (by norm_num), hm 9 0, hm 8 4, hAA 8 3 (by norm_num), hm 8 2,
    hXX 8 1 (by norm_num), hm 8 0, hm 7 4, hAA 7 3 (by norm_num), hm 7 2, hXX 7 1 (by norm_num),
    hm 7 0, hm 6 6, hAA 6 5 (by norm_num), hm 6 4, hAA 6 3 (by norm_num), hm 6 2,
    hXX 6 1 (by norm_num), hm 6 0, hm 5 7, hm 5 6, hAA 5 5 (by norm_num), hm 5 4,
    hAA 5 3 (by norm_num), hm 5 2, hXX 5 1 (by norm_num), hm 5 0, hAA 4 8 (by norm_num), hm 4 7,
    hm 4 6, hAA 4 5 (by norm_num), hm 4 4, hAA 4 3 (by norm_num), hm 4 2, hXX 4 1 (by norm_num),
    hm 4 0, hAA 3 9 (by norm_num), hAA 3 8 (by norm_num), hm 3 7, hAA 3 6 (by norm_num),
    hAA 3 5 (by norm_num), hm 3 4, hAA 3 3 (by norm_num), hm 3 2, hXX 3 1 (by norm_num), hm 3 0,
    hAA 2 9 (by norm_num), hAA 2 8 (by norm_num), hm 2 7, hAA 2 6 (by norm_num), hm 2 5, hm 2 4,
    hAA 2 3 (by norm_num), hm 2 2, hXX 2 1 (by norm_num), hAA 1 9 (by norm_num), hm 1 8, hm 1 7,
    hAA 1 6 (by norm_num), hm 1 5, hm 1 4, hAA 1 3 (by norm_num), hm 1 2, hAA 0 9 (by norm_num),
    hm 0 8, hm 0 7, hAA 0 6 (by norm_num), hm 0 5, hAA 0 4 (by norm_num), hAA 0 3 (by norm_num), hX,
    hA, hX', hA', mul_nonneg hX hA, mul_nonneg hX hX, mul_nonneg hA hA,
    mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

/-- `Z > 0`, so `T_x > 0`. -/
theorem urcx_Z_pos {x a : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (ha : 1 ≤ a)
    (ha2 : a ≤ 4 / 3) :
    0 < urcxZ (urcxl a) (1 + x) (urcK x a) (a + urcbp x a) := by
  obtain ⟨X, rfl⟩ : ∃ X, x = 13 / 6 + X := ⟨x - 13 / 6, by ring⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = 4 / 3 - A := ⟨4 / 3 - a, by ring⟩
  have hX : 0 ≤ X := by linarith
  have hX' : X ≤ 7 / 30 := by linarith
  have hA : 0 ≤ A := by linarith
  have hA' : A ≤ 1 / 3 := by linarith
  obtain ⟨hm, hAA, hXX⟩ := urcx_box hX hX' hA hA'
  clear hx hx2 ha ha2
  unfold urcxZ urcxl urcK urcbp
  linarith only [hXX 2 1 (by norm_num), hm 0 3, hX, hA, hX', hA', mul_nonneg hX hA,
    mul_nonneg hX hX,
    mul_nonneg hA hA, mul_nonneg hX (sub_nonneg.2 hA'), mul_nonneg hA (sub_nonneg.2 hA'),
    mul_nonneg hX (sub_nonneg.2 hX'), mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hA')]

end SmoothedOctagon
