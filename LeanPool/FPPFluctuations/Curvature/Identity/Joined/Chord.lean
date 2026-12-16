/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Algebra.Order.Round

/-! Rounding the chord's heights at the shell cuts (pl:3640–3641). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Rounding the height along the chord changes each transverse increment by at most
one lattice unit. At every intermediate cut the offset stays within half a unit of
the interpolated endpoint offsets. -/
theorem joined_round_chord (L : ℕ) (i₀ a b y w : ℤ) (hab : a < b) (t h : ℝ) :
    let x := cutSite L (i₀ + a) y
    let v := cutSite L (i₀ + b) w
    ∃ z : ℤ → ℤ, z a = y ∧ z b = w ∧
      (∀ j : ℤ, a ≤ j → j ≤ b →
        |lineOffset t h (cutSite L (i₀ + j) (z j))| ≤
          |lineOffset t h x| + |lineOffset t h v| + 1 / 2) ∧
      ∀ j k : ℤ,
        |lineOffset t 0 (cutSite L (i₀ + k) (z k) - cutSite L (i₀ + j) (z j)) -
            (((k : ℝ) - j) / ((b : ℝ) - a)) * lineOffset t 0 (v - x)| ≤ 1 := by
  dsimp only
  let m := (b : ℝ) - a
  let f (i : ℤ) := ((i : ℝ) - a) / m
  let height (i : ℤ) := (y : ℝ) + f i * ((w : ℝ) - y)
  let z (i : ℤ) := round (height i)
  let R (i : ℤ) := (z i : ℝ) - height i
  let O (i d : ℤ) := lineOffset t h (cutSite L (i₀ + i) d)
  let P (i : ℤ) := height i - h - t * (((i₀ : ℝ) + i) * L)
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast hab)
  have hfa : f a = 0 := by simp only [f, sub_self, zero_div]
  have hfb : f b = 1 := div_self hm.ne'
  have hO (i d : ℤ) : O i d = (d : ℝ) - h - t * (((i₀ : ℝ) + i) * L) := by
    simp only [O, lineOffset, cutSite, vtx, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  have hPO (i : ℤ) : O i (z i) = P i + R i := by rw [hO]; dsimp [P, R]; ring
  have hround (i : ℤ) : |R i| ≤ 1 / 2 := by
    dsimp only [R, z]
    rw [abs_sub_comm]
    exact abs_sub_round _
  have hf₀ (i : ℤ) (hi : a ≤ i) : 0 ≤ f i :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hi)) hm.le
  have hf₁ (i : ℤ) (hi : i ≤ b) : f i ≤ 1 :=
    (div_le_one hm).mpr (sub_le_sub_right (by exact_mod_cast hi) _)
  have hPf (i : ℤ) : P i = (1 - f i) * O a y + f i * O b w := by
    rw [hO, hO]
    dsimp [P, height, f, m]
    have hm' : (b : ℝ) - a ≠ 0 := hm.ne'
    field_simp [hm']
    ring
  have hR (j k : ℤ) : |R k - R j| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [hround k, hround j])
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · simp only [z, height, hfa, zero_mul, add_zero, round_intCast]
  · have hh : height b = (w : ℝ) := by dsimp [height]; rw [hfb]; ring
    simp only [z, hh, round_intCast]
  · intro j hj₁ hj₂
    change |O j (z j)| ≤ |O a y| + |O b w| + 1 / 2
    rw [hPO, hPf]
    have h₀ := hf₀ j hj₁
    have h₁ := hf₁ j hj₂
    have h' : 0 ≤ 1 - f j := sub_nonneg.mpr h₁
    calc
      _ ≤ |(1 - f j) * O a y + f j * O b w| + |R j| := abs_add_le _ _
      _ ≤ ((1 - f j) * |O a y| + f j * |O b w|) + 1 / 2 := by
        apply add_le_add _ (hround j)
        simpa only [abs_mul, abs_of_nonneg h', abs_of_nonneg h₀] using
          abs_add_le ((1 - f j) * O a y) (f j * O b w)
      _ ≤ _ := by
        have h₁' := mul_le_mul_of_nonneg_right (show 1 - f j ≤ 1 by linarith) (abs_nonneg (O a y))
        have h₂' := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (O b w))
        linarith only [h₁', h₂']
  · intro j k
    simp only [← lineOffset_sub t h]
    change |O k (z k) - O j (z j) - (((k : ℝ) - j) / m) * (O b w - O a y)| ≤ 1
    rw [hPO, hPO, hPf k, hPf j]
    have hf : ((k : ℝ) - j) / m = f k - f j := by dsimp [f]; ring
    rw [hf]
    convert hR j k using 2
    ring

end FPPCurvature
