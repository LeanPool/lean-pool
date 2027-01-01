/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.MeasuredDispersion

/-! # The signed dispersion certificate on the live slow branch -/

@[expose] public section

namespace C19KdV

open C19Bogoliubov C19Jeans C19Core.CoarseGraining LeanDirac Filter Set
open scoped Topology
noncomputable section

private theorem slow_correction_upper {s : ℝ} (hs : s ∈ slowBand) :
    slopeCorrection s < 1/2000 := by
  change (64/1000 : ℝ) < s ∧ s < 65/1000 at hs
  have h2 := hs.2
  have h1 := hs.1
  have hp : 0 < s := by linarith
  have hpow2 : (64/1000 : ℝ)^2 < s^2 ∧ s^2 < (65/1000 : ℝ)^2 :=
    ⟨pow_lt_pow_left₀ h1 (by norm_num) (by decide), pow_lt_pow_left₀ h2 hp.le (by decide)⟩
  have hpow3 : (64/1000 : ℝ)^3 < s^3 ∧ s^3 < (65/1000 : ℝ)^3 :=
    ⟨pow_lt_pow_left₀ h1 (by norm_num) (by decide), pow_lt_pow_left₀ h2 hp.le (by decide)⟩
  have hden : slopeSecant s s < 0 := by
    unfold slopeSecant
    apply mul_neg_of_pos_of_neg seed_rest_positive
    have hpos : 0 < s+s := by positivity
    have h := mul_lt_mul_of_pos_right seed_effective_inertia_bounds.2 hpos
    linarith [seed_linear_bounds.1]
  unfold slopeCorrection
  apply (div_lt_iff_of_neg hden).2
  unfold spatialSecant slopeSecant radialLinear phaseBlock
    matterGap regulatorGap linearCoefficient effectiveInertia matterStiffness
    regulatorStiffness mixingSquared radialRest chiRadial
    carrierSinSq carrierCos timeFactor restRate seed occupation gamma timeStep
    centeredPhaseRateSq calibrationWell wellSlope
  norm_num
  linarith only [h1,h2,hpow2.1,hpow2.2,hpow3.1,hpow3.2]

theorem slow_cubic_negative {s : ℝ} (hs : s ∈ slowBand) : cubicFrequency s < 0 := by
  have h := slow_correction_upper hs
  change (64/1000 : ℝ) < s ∧ s < 65/1000 at hs
  have hp : 0 < s := by linarith [hs.1]
  have hh : s^2 < (65/1000:ℝ)^2 := pow_lt_pow_left₀ hs.2 hp.le (by decide)
  unfold cubicFrequency squaredCorrection
  apply div_neg_of_neg_of_pos _ (by positivity)
  norm_num [timeStep]
  nlinarith only [h, hs.1, hh]

/-- A fixed occupied background realizes the negative cubic phase correction in sound
with a nonzero regulator response. -/
theorem slow_live_cubic :
    ∃ s : ℝ, IsolatedSlope (64/1000) (65/1000) s ∧ cubicFrequency s < 0 ∧
      Tendsto (fun n => (omega (64/1000) (65/1000) s n - Real.sqrt (6*s)*pitch n) / pitch n^3)
        atTop (𝓝 (cubicFrequency s)) ∧
      ∀ᶠ n in atTop, ∃ u,
        LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0 seed (periodicSymbol n)
          (periodicRoot (64/1000) (65/1000) s n) u := by
  obtain ⟨s, hs⟩ := slow_slope_exists
  refine ⟨s, hs, slow_cubic_negative hs.interior, cubic_frequency_limit hs (by norm_num), ?_⟩
  filter_upwards [periodic_root_exact hs, periodic_small_symbol] with n hn hk
  exact exact_sound (periodic_spatial_mode n) (axis_ripple_origin (n+3) 1) hk (Or.inl hn.1) hn.2

end

end C19KdV
