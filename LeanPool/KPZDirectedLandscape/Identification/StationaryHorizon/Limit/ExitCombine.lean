/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.ExitCalculus

/-! # Combining the three bounds of the exit-point estimate (memo node SH11, step 5)

Memo §3.3, step 5, in scaled units: with `d = y - x`, the advantage of a start `x` over the start
`0` is

`R(x) - R(0) + S_N(x, y) - S_N(0, y)`.

On the event where the barrier holds (parameter `m`), the start `0` is not too low (parameter `m₂`)
and the initial path grows at most linearly with slope `a` (`|R(x) - R(0) - a x| ≤ C + |x|`), this
advantage is `< -1` whenever `|x| > exitRadius` and `s = N^{1/6}` is large
(`exit_deterministic`). The two conditions on `s` are `exitL a B ≤ s²` and
`(m + B)/s² + 8B/s ≤ 1`. -/

public section

namespace KPZIdentification.StationaryHorizon

/-- The threshold `L` of `penalty_lower` used for the exit estimate. -/
@[expose] noncomputable def exitL (a B : ℝ) : ℝ := 2 * (|a| + 2 + 6 * B) + 2

/-- The exit radius: outside `[-exitRadius, exitRadius]` no start competes with `0`. -/
@[expose] noncomputable def exitRadius (a C m B m₂ y : ℝ) : ℝ :=
  |y| + max ((|a| + 1) * |y| + C + m + 7 * B + 4 * y ^ 2 + m₂ * (1 + |y|) + 2) (exitL a B)

theorem exitL_pos {a B : ℝ} (hB : 0 ≤ B) : 0 < exitL a B := by
  unfold exitL; positivity

/-- Lower bound for the scaled sheet at the start `0`, from the one-point bound. -/
theorem start_lower {s y m₂ ℓ T : ℝ} (hs : 1 ≤ s) (hm₂ : 0 ≤ m₂) (hT_def : T = 1 + 2 * y / s ^ 2)
    (hT : 0 < T) (hℓ : ¬ m₂ * (Real.sqrt T * s⁻¹) ≤ |ℓ - 2 * (s ^ 3 * Real.sqrt T)|) :
    -(4 * y ^ 2) - m₂ * (1 + |y|) ≤ s * (ℓ - 2 * s ^ 3 - 2 * y * s) := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 := by positivity
  set r := Real.sqrt T
  have hr0 : 0 ≤ r := Real.sqrt_nonneg T
  have hr2 : r ^ 2 = T := Real.sq_sqrt hT.le
  push Not at hℓ
  have hlow : 2 * (s ^ 3 * r) - m₂ * (r * s⁻¹) < ℓ := by
    have := neg_abs_le (ℓ - 2 * (s ^ 3 * r))
    linarith
  have hy : 2 * y * s ^ 2 = s ^ 4 * (r ^ 2 - 1) := by rw [hr2, hT_def]; field_simp; ring
  have hmul : s * (ℓ - 2 * s ^ 3 - 2 * y * s) ≥
      s * (2 * (s ^ 3 * r) - m₂ * (r * s⁻¹)) - 2 * s ^ 4 - 2 * y * s ^ 2 := by
    nlinarith
  have hss : s * (m₂ * (r * s⁻¹)) = m₂ * r := by field_simp
  have hsq : s ^ 4 * (r - 1) ^ 2 ≤ 4 * y ^ 2 := by
    have h1 : (r - 1) ^ 2 ≤ (r ^ 2 - 1) ^ 2 := by nlinarith
    have h2 : s ^ 4 * (r ^ 2 - 1) ^ 2 = 4 * y ^ 2 := by
      have : s ^ 4 * (r ^ 2 - 1) = 2 * y * s ^ 2 := hy.symm
      have h3 : (s ^ 4 * (r ^ 2 - 1)) ^ 2 = (2 * y * s ^ 2) ^ 2 := by rw [this]
      have h4 : s ^ 4 * (s ^ 4 * (r ^ 2 - 1) ^ 2) = s ^ 4 * (4 * y ^ 2) := by nlinarith
      exact mul_left_cancel₀ (by positivity) h4
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ s ^ 4)
    linarith
  have hr1 : r ≤ 1 + |y| := by
    have h : r ≤ 1 + |y| / s ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : T ≤ 1 + 2 * (|y| / s ^ 2) := by
        rw [hT_def]
        have : y / s ^ 2 ≤ |y| / s ^ 2 := div_le_div_of_nonneg_right (le_abs_self y) hs2.le
        have : 2 * y / s ^ 2 = 2 * (y / s ^ 2) := by ring
        linarith
      nlinarith [sq_nonneg (|y| / s ^ 2)]
    have : |y| / s ^ 2 ≤ |y| := div_le_self (abs_nonneg y) (by nlinarith)
    linarith
  have hm2r : m₂ * r ≤ m₂ * (1 + |y|) := mul_le_mul_of_nonneg_left hr1 hm₂
  nlinarith

/-- **Exit estimate, deterministic part** (memo §3.3, step 5). -/
theorem exit_deterministic {a C m B m₂ y s x Rx R0 Sx S0 : ℝ} (hs : 1 ≤ s) (hB : 0 ≤ B)
    (hsL : exitL a B ≤ s ^ 2)
    (hsmall : (m + B) / s ^ 2 + 8 * B / s ≤ 1) (hx : exitRadius a C m B m₂ y < |x|)
    (hu : 0 ≤ 1 + 2 * (y - x) / s ^ 2)
    (hSx : Sx ≤ -(s ^ 4 * (Real.sqrt (1 + 2 * (y - x) / s ^ 2) - 1) ^ 2) +
      (1 + |y - x| / s ^ 2) * (m + B) + 2 * B * (3 * Real.sqrt |y - x| + 4 * |y - x| / s))
    (hS0 : -(4 * y ^ 2) - m₂ * (1 + |y|) ≤ S0) (hR : |Rx - R0 - a * x| ≤ C + |x|) :
    Rx + Sx < R0 + S0 - 1 := by
  set d := y - x with hd_def
  set D := |d|
  have hD0 : 0 ≤ D := abs_nonneg d
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hxyd : |x| ≤ |y| + D := by
    have : x = y - d := by rw [hd_def]; ring
    rw [this]; exact abs_sub _ _
  have hDbig : max ((|a| + 1) * |y| + C + m + 7 * B + 4 * y ^ 2 + m₂ * (1 + |y|) + 2)
      (exitL a B) < D := by
    have : |x| ≤ |y| + D := hxyd
    unfold exitRadius at hx
    linarith
  have hD1 := (le_max_left _ _).trans_lt hDbig
  have hD2 := (le_max_right _ _).trans_lt hDbig
  -- penalty
  have hpen := penalty_lower hs hu (exitL_pos hB) hD2.le hsL
  -- growth of the initial path
  have hRx : Rx - R0 ≤ (|a| + 1) * (|y| + D) + C := by
    have h1 : Rx - R0 ≤ a * x + C + |x| := by linarith [le_abs_self (Rx - R0 - a * x)]
    have h2 : a * x ≤ |a| * |x| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 : |a| * |x| ≤ |a| * (|y| + D) := mul_le_mul_of_nonneg_left hxyd (abs_nonneg a)
    nlinarith
  -- error terms
  have hsqrt : Real.sqrt D ≤ 1 + D := by
    nlinarith [Real.sq_sqrt hD0, Real.sqrt_nonneg D, sq_nonneg (Real.sqrt D - 1)]
  have herr : (1 + D / s ^ 2) * (m + B) + 2 * B * (3 * Real.sqrt D + 4 * D / s) ≤
      m + B + 6 * B * (1 + D) + D := by
    have h1 : (1 + D / s ^ 2) * (m + B) + 2 * B * (3 * Real.sqrt D + 4 * D / s) =
        m + B + 6 * B * Real.sqrt D + D * ((m + B) / s ^ 2 + 8 * B / s) := by
      field_simp; ring
    have h2 : D * ((m + B) / s ^ 2 + 8 * B / s) ≤ D := by nlinarith
    have h3 : 6 * B * Real.sqrt D ≤ 6 * B * (1 + D) := by nlinarith
    linarith
  unfold exitL at hpen
  nlinarith

end KPZIdentification.StationaryHorizon
