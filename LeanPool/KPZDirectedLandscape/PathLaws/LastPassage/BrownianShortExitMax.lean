/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail

/-! # Brownian short exit max -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws

/-- Brownian tail route, Step 4: a short horizontal exit is controlled by
an absolute Brownian maximum. -/
theorem brownian_short_exit_max_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → C(ℝ≥0, ℝ)) (hB : IsBrownianReal (fun u ω => B ω u) μ)
    (p : ℝ≥0) (hp : 0 < p) (x d : ℝ) (hx : 0 < x)
    (hd : 0 ≤ d) (hdp : d * (p : ℝ) ≤ x / 4) :
    μ {ω | ∃ u : ℝ≥0, u ≤ p ∧ x / 2 ≤ Real.sqrt 2 * B ω u + d * u} ≤
      ENNReal.ofReal (4 * Real.exp (-(x ^ 2) / (64 * (p : ℝ)))) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : 0 < x / (4 * Real.sqrt 2) := div_pos hx (by positivity)
  -- The drift contributes at most one quarter of the threshold.
  have hsub : {ω | ∃ u : ℝ≥0, u ≤ p ∧ x / 2 ≤ Real.sqrt 2 * B ω u + d * u} ⊆
      {ω | x / (4 * Real.sqrt 2) ≤ pathAbsMax p (B ω)} := by
    intro ω hω
    obtain ⟨u, hu, hval⟩ := hω
    have hud : d * (u : ℝ) ≤ d * (p : ℝ) := mul_le_mul_of_nonneg_left hu hd
    have hmax := (pathAbsMax_le_iff_provider p (B ω) _).1 le_rfl u hu
    have habs : B ω u ≤ |B ω u| := le_abs_self _
    have hprod : Real.sqrt 2 * B ω u ≤ Real.sqrt 2 * pathAbsMax p (B ω) :=
      mul_le_mul_of_nonneg_left (habs.trans hmax) hs.le
    apply (div_le_iff₀ (by positivity : 0 < 4 * Real.sqrt 2)).2
    nlinarith only [hval, hud, hdp, hprod]
  -- Apply the sealed Brownian maximum estimate through its provider.
  calc
    _ ≤ μ {ω | x / (4 * Real.sqrt 2) ≤ pathAbsMax p (B ω)} := measure_mono hsub
    _ ≤ ENNReal.ofReal (4 * Real.exp (-((x / (4 * Real.sqrt 2)) ^ 2) /
        (2 * (p : ℝ)))) := brownian_abs_max_tail_le_provider μ B hB p hp _ ha
    _ = _ := by
      apply congrArg (fun z : ℝ => ENNReal.ofReal (4 * Real.exp z))
      rw [div_pow, mul_pow, hs2]
      ring

/-- Brownian tail route, Step 4: the drift difference at the moderate scale
satisfies the short-exit maximum bound. -/
theorem brownian_short_exit_max_moderate_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → C(ℝ≥0, ℝ)) (hB : IsBrownianReal (fun u ω => B ω u) μ)
    (p : ℝ≥0) (hp : 0 < p) (n ε : ℝ) (hn : 0 < n)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 32) :
    μ {ω | ∃ u : ℝ≥0, u ≤ p ∧ (p : ℝ) ^ 2 / n / 2 ≤
      Real.sqrt 2 * B ω u + (3 * ε * (p : ℝ) / n) * u} ≤
      ENNReal.ofReal (4 * Real.exp (-(((p : ℝ) ^ 2 / n) ^ 2) / (64 * (p : ℝ)))) := by
  have hp' : (0 : ℝ) < p := hp
  apply brownian_short_exit_max_le μ B hB p hp _ _ (by positivity) (by positivity)
  have hε3 : 3 * ε ≤ 1 / 4 := by linarith
  have hsq : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg _
  have hmul := mul_nonneg (sub_nonneg.mpr hε3) hsq
  have hn' : n ≠ 0 := ne_of_gt hn
  apply (le_div_iff₀ (by positivity : 0 < (4 : ℝ))).2
  field_simp
  nlinarith

end PathLaws
