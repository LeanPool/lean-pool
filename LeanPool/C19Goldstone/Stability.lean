/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone.Goldstone
public import LeanPool.C19JeansInstability.Threshold

/-! # Scoped stability tests for the fixed occupied phase orbit -/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Complex Set
noncomputable section

theorem seed_cutoff_linear_positive : 0 < cutoffLinear seed := by
  norm_num [cutoffLinear, seed, gamma, occupation, calibrationWell, wellSlope]

/-- The static radial cutoff is positive at every nonnegative spatial symbol
on this exact occupied orbit. -/
theorem seed_cutoff_positive (k : ℝ) (hk : 0 ≤ k) :
    0 < cutoffPolynomial seed k := by
  have hb : 0 < seed := seed_background.positive
  have ho : 0 < occupation seed := occupation_pos seed_background.belowVacuum
  have hw : 0 < wellSlope seed - 1 := sub_pos.mpr seed_well_slope
  unfold cutoffPolynomial
  have hfirst : 0 ≤ (2 * gamma * seed) * k ^ 2 := by
    unfold gamma
    positivity
  have hsecond : 0 ≤ cutoffLinear seed * k :=
    mul_nonneg seed_cutoff_linear_positive.le hk
  have hthird : 0 < 4 * occupation seed * seed * (wellSlope seed - 1) := by
    positivity
  linarith

/-- Excludes exponentially growing modes with a positive *real* temporal
parameter. This is not an all-spectrum or nonlinear orbital stability bound. -/
theorem no_positive_real_temporal_root {k : ℝ} (hk : 0 < k) :
    ¬ ∃ d : ℝ, 0 < d ∧ determinant seed k d = 0 := by
  rw [positive_root_iff seed_background hk]
  exact not_lt.mpr (seed_cutoff_positive k hk.le).le

/-- Each certified acoustic branch has a unit temporal multiplier at every
finite pitch in its admissible band. -/
theorem acoustic_multiplier_unit {k s : ℝ} (hk : k ∈ Ioo (0 : ℝ) (1 / 8))
    (hs : s ∈ slowBand ∨ s ∈ fastBand) (m : ℕ) :
    normSq ((tone k s) ^ m) = 1 := by
  rw [map_pow, (tone_laws hk hs).2.1, one_pow]

theorem real_mode_component_bound {z v : ℂ} (hz : normSq z = 1) (m : ℕ) :
    |(v * z ^ m).re| ≤ ‖v‖ := by
  have hsq : normSq (z ^ m) = 1 := by rw [map_pow, hz, one_pow]
  have hn : ‖z ^ m‖ = 1 := by
    rw [normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (z ^ m)]
  calc
    |(v * z ^ m).re| ≤ ‖v * z ^ m‖ := Complex.abs_re_le_norm _
    _ = ‖v‖ * ‖z ^ m‖ := norm_mul _ _
    _ = ‖v‖ := by rw [hn, mul_one]

/-- A selected finite-pitch mode stays bounded for all native ticks in each
of the four linearized coordinates. The bound is its prepared eigenvector norm,
so this does not imply stability for arbitrary disturbances. -/
theorem acoustic_mode_component_bounds {k s : ℝ}
    (hk : k ∈ Ioo (0 : ℝ) (1 / 8))
    (hs : s ∈ slowBand ∨ s ∈ fastBand)
    (u : Components ℂ) (m : ℕ) :
    |(realHistory (tone k s) u m).matterRadial| ≤ ‖u.matterRadial‖ ∧
    |(realHistory (tone k s) u m).matterAngular| ≤ ‖u.matterAngular‖ ∧
    |(realHistory (tone k s) u m).chiRadial| ≤ ‖u.chiRadial‖ ∧
    |(realHistory (tone k s) u m).chiAngular| ≤ ‖u.chiAngular‖ := by
  have hz := (tone_laws hk hs).2.1
  simp only [realHistory]
  exact ⟨real_mode_component_bound hz m, real_mode_component_bound hz m,
    real_mode_component_bound hz m, real_mode_component_bound hz m⟩

end
end C19Goldstone
