/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! Scale comparisons and absorption of the three window errors in the Jensen gap. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Filter

/-- At a bounded multiple of the reference slope radius, reduced norms cost at most
a constant times the reference symmetric second difference. -/
theorem profileRoot_profileK_le_profileE (μ : PtNorm 1) (t : ℝ)
    {p C u₀ : ℝ} (hC : 0 < C)
    (htangent : ∀ u : ℝ, 0 < u → u ≤ u₀ →
      regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t u ∧
      regTangent μ t (deriv (slopeCost μ) t) (-u) ≤ C * secondDiff μ t u)
    (hpower : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
      secondDiff μ t v ≤ C * (v / u) ^ p * secondDiff μ t u)
    {l L b y : ℝ} (hl : 0 < l) (hL : l ≤ L) (hL' : L ≤ 4 * l) (hb : 0 < b)
    (hsmall : 6 * (b * scaleU μ l t) ≤ u₀) (hy : |y / L| ≤ 6 * (b * scaleU μ l t)) :
    profileK μ t L y ≤ (4 * C ^ 2 * (6 : ℝ) ^ p) * profileE μ t l b := by
  let r := b * scaleU μ l t
  let u := y / L
  have hr : 0 < r := mul_pos hb (scaleU_pos μ hl t)
  have hL₀ : 0 < L := hl.trans_le hL
  have hu : -6 * r ≤ u ∧ u ≤ 6 * r := by
    exact ⟨by linarith only [(abs_le.mp hy).1], (abs_le.mp hy).2⟩
  let s := (u + 6 * r) / (12 * r)
  have hs : 0 ≤ s := div_nonneg (by linarith only [hu.1]) (by positivity)
  have hs' : s ≤ 1 := (div_le_iff₀ (by positivity : 0 < 12 * r)).2 (by linarith only [hu.2])
  have hid : s * (6 * r) + (1 - s) * (-(6 * r)) = u := by
    dsimp [s]
    field_simp [hr.ne']
    ring
  have hconv := (slopeCost_convexOn μ).2 (Set.mem_univ (t + 6 * r)) (Set.mem_univ (t + -(6 * r)))
    hs (sub_nonneg.mpr hs') (by ring)
  simp only [smul_eq_mul, show s * (t + 6 * r) + (1 - s) * (t + -(6 * r)) = t + u by
    linarith only [hid]] at hconv
  have htan : regTangent μ t (deriv (slopeCost μ) t) u ≤
      s * regTangent μ t (deriv (slopeCost μ) t) (6 * r) +
        (1 - s) * regTangent μ t (deriv (slopeCost μ) t) (-(6 * r)) := by
    unfold regTangent
    have hh := congrArg (deriv (slopeCost μ) t * ·) hid
    nlinarith only [hconv, hh]
  obtain ⟨hp, hm⟩ := htangent (6 * r) (by positivity) hsmall
  have hB := (add_le_add (mul_le_mul_of_nonneg_left hp hs)
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hs')) : _ ≤ _)
  have htan' : regTangent μ t (deriv (slopeCost μ) t) u ≤ C * secondDiff μ t (6 * r) := by
    linarith only [htan, hB]
  have h6 := hpower r (6 * r) hr (by linarith only [hr]) hsmall
  rw [mul_div_cancel_right₀ _ hr.ne'] at h6
  have hnon : 0 ≤ secondDiff μ t r := secondDiff_nonneg μ t r
  calc
    _ ≤ L * (C * secondDiff μ t (6 * r)) := mul_le_mul_of_nonneg_left htan' hL₀.le
    _ ≤ L * (C * (C * 6 ^ p * secondDiff μ t r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hC.le) hL₀.le
    _ ≤ (4 * l) * (C * (C * 6 ^ p * secondDiff μ t r)) :=
      mul_le_mul_of_nonneg_right hL' (by positivity)
    _ = _ := by dsimp [profileE, r]; ring

/-- Positive powers dominate the cost-window error at a smaller power of the tail parameter. -/
theorem profileRoot_eventually_window_error {C k p : ℝ} (hC : 0 < C) (hk : 0 < k) (hp : 0 < p) :
    ∃ δ b₀ : ℝ, 0 < δ ∧ 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      2 * C * (b ^ δ + Real.log (2 + 20 * b)) ^ C ≤ k * b ^ p := by
  let δ := p / (2 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδC : δ * C = p / 2 := by dsimp [δ]; field_simp
  let M := 1 + (22 : ℝ) ^ δ / δ
  have hM : 0 < M := by dsimp [M]; positivity
  let D := 2 * C * M ^ C
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (half_pos hp)).const_mul_atTop hk).eventually_ge_atTop D)
  refine ⟨δ, max 1 b₀, hδ, le_max_left _ _, fun b hb => ?_⟩
  have hb₁ := (le_max_left 1 b₀).trans hb
  have hbpos := zero_lt_one.trans_le hb₁
  have hh : Real.log (2 + 20 * b) ≤ (22 : ℝ) ^ δ * b ^ δ / δ := by
    have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ 2 + 20 * b) hδ
    have h := Real.rpow_le_rpow (by linarith : 0 ≤ 2 + 20 * b)
      (by linarith : 2 + 20 * b ≤ 22 * b) hδ.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 22) hbpos.le] at h
    exact hlog.trans (div_le_div_of_nonneg_right h hδ.le)
  calc
    _ ≤ 2 * C * (M * b ^ δ) ^ C := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hC.le) (by positivity)
      · exact add_nonneg (by positivity) (Real.log_nonneg (by linarith))
      · dsimp [M]
        calc
          _ ≤ b ^ δ + 22 ^ δ * b ^ δ / δ := add_le_add_right hh _
          _ = _ := by ring
    _ = D * b ^ (p / 2) := by
      rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_mul hbpos.le, hδC]
      dsimp [D]
      ring
    _ ≤ _ := by
      have h := hb₀ b ((le_max_right 1 b₀).trans hb)
      calc
        _ ≤ k * b ^ (p / 2) * b ^ (p / 2) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hbpos]; congr 2; ring

end FPPCurvature
