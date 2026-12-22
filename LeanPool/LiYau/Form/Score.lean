/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.EntropyKernel
public import LeanPool.LiYau.LogTimeUpper
public import LeanPool.LiYau.TheoremC

/-! # The score bound in the form of Corollary 4.6 -/

@[expose] public section

open MeasureTheory Real

namespace LiYau.FormData.IsDirichlet.Kernel

/-- A common upper bound for the coefficients of Λ, 1/t and (d/t)². -/
noncomputable def scoreCostSq (A δ : ℝ) : ℝ :=
  max (7 / 2 + A) (max (δ ^ 2)
    (2 * A * (log 2 - log (2 * thetaA A) + 1) + 2 * δ ^ 2 + 2 * δ * log 4))

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] [CompleteSpace X] [μ.IsOpenPosMeasure]
  (h : D.IsDirichlet) (d : h.EnergyDominant) (m : h.Intrinsic d)
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {A Λ δ t : ℝ}

include K m in
/-- Corollary 4.6, `cor:score`. The constant depends only on A and δ. -/
theorem score_bound (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (ht : 0 < t) (x : X) :
    ∀ᵐ y ∂μ, √(h.localGamma d (fun z => log (p t x z)) y) ≤
      √(scoreCostSq A δ) * (√Λ + 1 / √t + dist x y / t) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.entropyOfLY h d m hδ L
  have ly : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  obtain ⟨hθ, hθ4, hθA⟩ := thetaA_spec hA
  -- The only remaining time-dependent logarithm contributes at most A/t + AΛ.
  let b := 2 * A * (log 2 - log (2 * thetaA A) + 1) + 2 * δ ^ 2 + 2 * δ * log 4
  have hlog : 2 * log (1 + √(Λ * t)) ≤ 1 + Λ * t := by
    linarith [log_le_sub_one_of_pos (show 0 < 1 + √(Λ * t) by positivity),
      sq_nonneg (√(Λ * t) - 1), sq_sqrt (mul_nonneg hΛ ht.le)]
  rw [← K.intrinsicHeat_pos_eq h d m ht]
  filter_upwards [G.score hA hΛ hδ hθ hθ4 hθA ly ht x] with y hy
  rw [log_mul (rpow_pos_of_pos two_pos _).ne' (exp_pos _).ne',
    log_rpow two_pos, log_exp, log_rpow (by positivity),
    log_div (by positivity) (by positivity)] at hy
  have hc : 7 / 2 + A ≤ scoreCostSq A δ := le_max_left _ _
  have hb : max (δ ^ 2) b ≤ scoreCostSq A δ := le_max_right _ _
  have hn := (by positivity : 0 ≤ 7 / 2 + A).trans hc
  rw [← sqrt_sq (by positivity : 0 ≤ √Λ + 1 / √t + dist x y / t), ← sqrt_mul hn]
  apply sqrt_le_sqrt
  refine hy.trans ?_
  calc
    _ ≤ (7 / 2 + A) * Λ + b / t + δ ^ 2 * (dist x y / t) ^ 2 := by
      -- After expanding the logarithms the difference is (A/t) times the slack in hlog.
      have u := mul_nonneg (div_nonneg hA.le ht.le) (sub_nonneg.mpr hlog)
      apply sub_nonneg.mp
      convert u using 1
      unfold b
      field_simp
      ring
    _ ≤ scoreCostSq A δ * (Λ + 1 / t + (dist x y / t) ^ 2) := by
      rw [mul_add, mul_add, mul_one_div]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc hΛ)
        (div_le_div_of_nonneg_right ((le_max_right _ _).trans hb) ht.le))
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb) (sq_nonneg _))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hn
      have e : (1 / √t) ^ 2 = 1 / t := by rw [div_pow, one_pow, sq_sqrt ht.le]
      linarith only [sq_sqrt hΛ, e, show 0 ≤ √Λ * (1 / √t) by positivity,
        show 0 ≤ (√Λ + 1 / √t) * (dist x y / t) by positivity]

end LiYau.FormData.IsDirichlet.Kernel
