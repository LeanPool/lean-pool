/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The rectangles in Lemma 3.3, in the scaled coordinates `sx-a` and `sy-b`. -/

public section

namespace IrregularRegular

/-- For each sign there is a square of radius `1/32` in scaled coordinates. Its
image under `(u,v) ↦ ((a+u)/s,(b+v)/s)` stays on the required side of the threshold,
with a margin `3/16` from the other three boundaries. -/
theorem threshold_rectangle (s a b : ℕ) (hs : 1 ≤ s) (hab : a ≤ b) (hb : b ≤ s)
    (hsum : a + b = s - 1 ∨ a + b = s) (present : Bool) :
    ∃ A B : ℝ, ∀ u v : ℝ, |u - A| ≤ 1 / 32 → |v - B| ≤ 1 / 32 →
      3 / 16 ≤ (a : ℝ) + u ∧ 3 / 16 ≤ (s : ℝ) - b - v ∧
      3 / 16 ≤ (b : ℝ) - a + v - u ∧ |u| + |v| ≤ 2 ∧
      (if present then (s : ℝ) < a + b + u + v else (a : ℝ) + b + u + v < s) := by
  have hrab : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hrb : (b : ℝ) ≤ s := by exact_mod_cast hb
  have hra : (0 : ℝ) ≤ a := by positivity
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rcases hsum with hsum | hsum
  · have hsum' : a + b + 1 = s := by omega
    have hS : (a : ℝ) + b + 1 = s := by exact_mod_cast hsum'
    cases present
    · refine ⟨1 / 4, 1 / 2, ?_⟩
      intro u v hu hv
      rw [abs_le] at hu hv
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?absolute, ?_⟩
      case absolute =>
        rw [abs_of_nonneg (by linarith only [hu.1, hu.2] : 0 ≤ u),
          abs_of_nonneg (by linarith only [hv.1, hv.2] : 0 ≤ v)]
        linarith only [hu.1, hu.2, hv.1, hv.2]
      all_goals linarith only [hrab, hrb, hra, hsr, hS, hu.1, hu.2, hv.1, hv.2]
    · refine ⟨1 / 2, 3 / 4, ?_⟩
      intro u v hu hv
      rw [abs_le] at hu hv
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, ?absolute, ?_⟩
      case absolute =>
        rw [abs_of_nonneg (by linarith only [hu.1, hu.2] : 0 ≤ u),
          abs_of_nonneg (by linarith only [hv.1, hv.2] : 0 ≤ v)]
        linarith only [hu.1, hu.2, hv.1, hv.2]
      all_goals linarith only [hrab, hrb, hra, hsr, hS, hu.1, hu.2, hv.1, hv.2]
  · have hS : (a : ℝ) + b = s := by exact_mod_cast hsum
    by_cases ha : a = 0
    · have hA : (a : ℝ) = 0 := by exact_mod_cast ha
      have hB : (b : ℝ) = s := by linarith
      cases present
      · refine ⟨1 / 4, -1 / 2, ?_⟩
        intro u v hu hv
        rw [abs_le] at hu hv
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?absolute, ?_⟩
        case absolute =>
          rw [abs_of_nonneg (by linarith only [hu.1, hu.2] : 0 ≤ u),
            abs_of_nonpos (by linarith only [hv.1, hv.2] : v ≤ 0)]
          linarith only [hu.1, hu.2, hv.1, hv.2]
        all_goals linarith only [hrab, hrb, hra, hsr, hS, hA, hB, hu.1, hu.2, hv.1, hv.2]
      · refine ⟨1 / 2, -1 / 4, ?_⟩
        intro u v hu hv
        rw [abs_le] at hu hv
        simp only [↓reduceIte]
        refine ⟨?_, ?_, ?_, ?absolute, ?_⟩
        case absolute =>
          rw [abs_of_nonneg (by linarith only [hu.1, hu.2] : 0 ≤ u),
            abs_of_nonpos (by linarith only [hv.1, hv.2] : v ≤ 0)]
          linarith only [hu.1, hu.2, hv.1, hv.2]
        all_goals linarith only [hrab, hrb, hra, hsr, hS, hA, hB, hu.1, hu.2, hv.1, hv.2]
    · have hA : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      cases present
      · refine ⟨-1 / 2, 1 / 4, ?_⟩
        intro u v hu hv
        rw [abs_le] at hu hv
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?absolute, ?_⟩
        case absolute =>
          rw [abs_of_nonpos (by linarith only [hu.1, hu.2] : u ≤ 0),
            abs_of_nonneg (by linarith only [hv.1, hv.2] : 0 ≤ v)]
          linarith only [hu.1, hu.2, hv.1, hv.2]
        all_goals linarith only [hrab, hrb, hra, hsr, hS, hA, hu.1, hu.2, hv.1, hv.2]
      · refine ⟨1 / 4, 1 / 2, ?_⟩
        intro u v hu hv
        rw [abs_le] at hu hv
        simp only [↓reduceIte]
        refine ⟨?_, ?_, ?_, ?absolute, ?_⟩
        case absolute =>
          rw [abs_of_nonneg (by linarith only [hu.1, hu.2] : 0 ≤ u),
            abs_of_nonneg (by linarith only [hv.1, hv.2] : 0 ≤ v)]
          linarith only [hu.1, hu.2, hv.1, hv.2]
        all_goals linarith only [hrab, hrb, hra, hsr, hS, hA, hu.1, hu.2, hv.1, hv.2]

end IrregularRegular
