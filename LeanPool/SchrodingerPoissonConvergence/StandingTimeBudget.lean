/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StandingReference

/-! # Exact temporal work factors of the standing comparison -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- The occupied comparison uses the exact massive root at its shifted
    stationary frequency squared. -/
def standingRoot (h k : ℝ) : ℂ := star (harmonicPhaseStep h k)

theorem standing_root_laws (h k : ℝ) (hk : 0 ≤ centeredPhaseRateSq h k) :
    ‖standingRoot h k‖ = 1 ∧ standingRoot h k + star (standingRoot h k) = 2 - (h : ℂ) ^ 2 * (k :
      ℂ) := by
  constructor
  · rw [standingRoot, norm_star]
    have ht := (harmonicPhaseStep_laws h k hk).1
    rw [normSq_eq_norm_sq] at ht
    nlinarith [norm_nonneg (harmonicPhaseStep h k)]
  · apply Complex.ext
    · simp [standingRoot, harmonicPhaseStep, pow_two, Complex.mul_re, Complex.mul_im]
      ring
    · simp [standingRoot, harmonicPhaseStep, pow_two, Complex.mul_re, Complex.mul_im]

/-- For a negative stationary energy, the exact standing and rest roots
    differ by at most `2 h |k−361|`. Both roots use the same centered step. -/
theorem standing_root_near_rest (h k : ℝ) (hh : 0 < h) (hh₁ : h ≤ 1 / 32)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 361) : ‖standingRoot h k - carrierStep h‖ ≤ 2 * h * |k - 361| := by
  let S := centeredPhaseRateSq h k
  let R := centeredPhaseRateSq h 361
  have hh₂ : h ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hh.le hh₁ 2
  have hprod := mul_le_mul hh₂ hk₁ hk₀ (sq_nonneg (1 / 32 : ℝ))
  have hS : 0 ≤ S := by
    unfold S centeredPhaseRateSq
    exact mul_nonneg hk₀ (by nlinarith only [hprod])
  have hR : 1 ≤ R := by unfold R centeredPhaseRateSq; nlinarith only [hh₂]
  have hsr : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
  have hprod' := mul_le_mul hh₂ (show k + 361 ≤ 722 by linarith only [hk₁]) (by positivity)
    (sq_nonneg (1 / 32 : ℝ))
  have hw₀ : 0 ≤ 1 - h ^ 2 * (k + 361) / 4 := by nlinarith only [hprod']
  have hw₁ : 1 - h ^ 2 * (k + 361) / 4 ≤ 1 := by
    have ht : 0 ≤ h ^ 2 * (k + 361) / 4 := by positivity
    exact sub_le_self _ ht
  have heq : S - R = (k - 361) * (1 - h ^ 2 * (k + 361) / 4) := by
    dsimp only [S, R, centeredPhaseRateSq]
    ring
  have hdiff : |S - R| ≤ |k - 361| := by
    rw [heq, abs_mul, abs_of_nonneg hw₀]
    exact mul_le_of_le_one_right (abs_nonneg _) hw₁
  have hrootEq : (Real.sqrt S - Real.sqrt R) * (Real.sqrt S + Real.sqrt R) = S - R := by
    linear_combination Real.sq_sqrt hS - Real.sq_sqrt (zero_le_one.trans hR)
  have hroot : |Real.sqrt S - Real.sqrt R| ≤ |k - 361| := by
    have ht : 1 ≤ Real.sqrt S + Real.sqrt R := by linarith only [Real.sqrt_nonneg S, hsr]
    refine (le_mul_of_one_le_right (abs_nonneg _) ht).trans ?_
    rw [← abs_of_nonneg (zero_le_one.trans ht), ← abs_mul, hrootEq]
    exact hdiff
  have hRe : (standingRoot h k - carrierStep h).re = (-h ^ 2 / 2) * (k - 361) := by
    simp [standingRoot, carrierStep, harmonicPhaseStep]
    ring
  have hIm : (standingRoot h k - carrierStep h).im = -h * (Real.sqrt S - Real.sqrt R) := by
    simp [standingRoot, carrierStep, harmonicPhaseStep, S, R]
    ring
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [hRe, hIm, abs_mul, abs_mul, abs_neg, abs_of_nonneg hh.le,
    abs_of_nonpos (show -h ^ 2 / 2 ≤ 0 by nlinarith only [sq_nonneg h])]
  have hh' : h ^ 2 ≤ h := by rw [pow_two]; exact mul_le_of_le_one_right hh.le (by linarith only
    [hh₁])
  have hrate := mul_le_mul_of_nonneg_right hh' (abs_nonneg (k - 361))
  have him := mul_le_mul_of_nonneg_left hroot hh.le
  have hpos : 0 ≤ h ^ 2 * |k - 361| := by positivity
  nlinarith only [hrate, him, hpos]

/-- Temporal variation of the standing matter in the rest-phase frame.
    The symmetric midpoint correction is quadratic in the root difference. -/
theorem standing_aligned_matter_bounds (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (p c : Profile CubicSite) (n power : ℕ) {R : ℝ} (hp : SpatialBound power p R) :
    let P := fun j => (standingReference w p c j).1
    SpatialBound power (centeredAlignedIncrement z P n) (‖w - z‖ * R) ∧
    SpatialBound power (fun i => centeredAlignedMean z P n i - P (n + 1) i) ((‖w - z‖ ^ 2 / 2) *
      R) := by
  intro P
  have hzStar : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, normSq_eq_norm_sq, hz, one_pow, ofReal_one]
  let inc := w ^ n * star z * (w - z) * (w + z) / 2
  let mid := w ^ n * star z * (w - z) ^ 2 / 2
  have hInc (i : CubicSite) : centeredAlignedIncrement z P n i = inc * p i := by
    simp only [centeredAlignedIncrement, P, standingReference, phaseScale, inc, pow_add]
    linear_combination (w ^ n * p i * z / 2) * hzStar
  have hMid (i : CubicSite) : centeredAlignedMean z P n i - P (n + 1) i = mid * p i := by
    simp only [centeredAlignedMean, P, standingReference, phaseScale, mid, pow_add, pow_one]
    linear_combination (w ^ n * p i * (w - z / 2)) * hzStar
  have hwz : ‖w + z‖ ≤ 2 := by have hs := norm_add_le w z; rw [hw, hz] at hs; linarith only [hs]
  have hIncNorm : ‖inc‖ ≤ ‖w - z‖ := by
    simp only [inc, norm_div, norm_mul, norm_pow, norm_star, hw, hz, one_pow, one_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (mul_le_mul_of_nonneg_left hwz
      (norm_nonneg _))
  have hMidNorm : ‖mid‖ = ‖w - z‖ ^ 2 / 2 := by
    simp only [mid, norm_div, norm_mul, norm_pow, norm_star, hw, hz, one_pow, one_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine ⟨((hp.mul_const inc).mono (mul_le_mul_of_nonneg_right hIncNorm hp.1)).of_site_norm_le
    (fun i => ?_),
    (by simpa only [hMidNorm] using hp.mul_const mid : SpatialBound power (fun i => mid * p i)
      _).of_site_norm_le
      (fun i => ?_)⟩
  · rw [hInc]
  · rw [hMid]

/-- The standing carrier leaves all spatial norm budgets of the reference
    matter valid at the phase-aligned midpoint. -/
theorem standing_aligned_mean_bound (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (p c : Profile CubicSite) (n power : ℕ) {R : ℝ} (hp : SpatialBound power p R) :
    SpatialBound power (centeredAlignedMean z (fun j => (standingReference w p c j).1) n) R := by
  let q := (star z * w ^ (n + 2) + z * w ^ n) / 2
  have hq : ‖q‖ ≤ 1 := by
    dsimp only [q]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have h := norm_add_le (star z * w ^ (n + 2)) (z * w ^ n)
    simpa only [norm_mul, norm_pow, norm_star, hw, hz, one_pow, one_mul, one_add_one_eq_two] using h
  have h (i : CubicSite) : centeredAlignedMean z (fun j => (standingReference w p c j).1) n i = q
    * p i := by
    simp only [centeredAlignedMean, standingReference, phaseScale, q]
    ring
  exact ((hp.mul_const q).mono (mul_le_of_le_one_left hp.1 hq)).of_site_norm_le
    (fun i => (congrArg norm (h i)).le)

/-- The actual stationary root supplies the phase-variation bound for the
    scaled profile. The factor 76 comes from the rest-root comparison and
    the C19 potential coefficient 38. -/
theorem standing_slow_root_bound (h delta freq : ℝ) (hh : 0 < h) (hh₁ : h ≤ 1 / 32)
    (hk₀ : 0 ≤ 361 + 38 * delta ^ 4 * freq) (hf : freq ≤ 0) :
    ‖standingRoot h (361 + 38 * delta ^ 4 * freq) - carrierStep h‖ ≤ 76 * |freq| * h * delta ^ 4
      := by
  have hd₀ : 0 ≤ delta ^ 4 := by positivity
  have hk₁ : 361 + 38 * delta ^ 4 * freq ≤ 361 := by
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hd₀ hf]
  refine (standing_root_near_rest h _ hh hh₁ hk₀ hk₁).trans_eq ?_
  rw [show 361 + 38 * delta ^ 4 * freq - 361 = 38 * delta ^ 4 * freq by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ 38 * delta ^ 4 by positivity)]
  ring

/-- The reference's aligned midpoint correction has the correct power for
    the slow energy induction when `h ≤ delta²`, with `eps = delta²`. -/
theorem standing_slow_midpoint_budget (h delta A C : ℝ) (hh : 0 < h) (hd : 0 < delta)
    (hd₁ : delta ≤ 1) (hhd : h ≤ delta ^ 2) (hAC : A ^ 2 / 2 ≤ C)
    (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hwz : ‖w - z‖ ≤ h * delta ^ 4 * A)
    (p c : Profile CubicSite) (hp : SpatialBound 2 p 1) (n : ℕ) :
    let ref := standingReference w p c
    SpatialBound 2 (fun i => centeredAlignedMean z (fun j => (ref j).1) n i - (ref (n + 1)).1 i)
      (C * delta ^ 9) := by
  intro ref
  refine (standing_aligned_matter_bounds z w hz hw p c n 2 hp).2.mono ?_
  have hd₂ : delta ^ 2 ≤ delta := by rw [pow_two]; exact mul_le_of_le_one_right hd.le hd₁
  have hhδ : h ≤ delta := hhd.trans hd₂
  have hh₂ : h ^ 2 ≤ delta := (pow_le_pow_left₀ hh.le hhδ 2).trans hd₂
  have hw₂ := pow_le_pow_left₀ (norm_nonneg _) hwz 2
  have h₁ := mul_le_mul_of_nonneg_right hh₂ (show 0 ≤ (A ^ 2 / 2) * delta ^ 8 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hAC (show 0 ≤ delta ^ 9 by positivity)
  nlinarith only [hw₂, h₁, h₂]

end
end C19SchrodingerPoisson
