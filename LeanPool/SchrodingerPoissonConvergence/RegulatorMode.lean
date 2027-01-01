/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.SlowMode

/-! # The root gap for a resolved C19 regulator wave mode -/

@[expose] public section

namespace C19SchrodingerPoisson

open C19Core.CoarseGraining Complex
noncomputable section

/-- A native spatial eigenvalue epsilon squared times lambda gives a
centered wave frequency of order epsilon, including the native timestep. -/
theorem regulator_mode_slow_time {u f : ℕ → ℂ} {h eps lam M T : ℝ}
    (hh : 0 < h) (he : 0 < eps) (hl : 0 < lam)
    (stable : h ^ 2 * (eps ^ 2 * lam) ≤ 2)
    (evolution : ∀ n, u (n + 2) =
      (2 - ((h ^ 2 * (eps ^ 2 * lam) : ℝ) : ℂ)) * u (n + 1) - u n + f n)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hM : 0 ≤ M)
    (hf : ∀ n, ‖f n‖ ≤ h ^ 2 * eps ^ 6 * M)
    {n : ℕ} (ht : (n : ℝ) * h * eps ^ 2 ≤ T) :
    ‖u n‖ / eps ^ 2 ≤ 2 * T * M / Real.sqrt lam * eps := by
  let K := eps ^ 2 * lam
  let z := harmonicPhaseStep h K
  have hK : 0 < K := by dsimp [K]; positivity
  have hs : 0 ≤ centeredPhaseRateSq h K := by
    unfold centeredPhaseRateSq
    apply mul_nonneg hK.le
    dsimp [K]
    linarith
  have hzSq : normSq z = 1 := (harmonicPhaseStep_laws h K hs).1
  have hz : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hzSq
    nlinarith [norm_nonneg z]
  have hr : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hzSq, Complex.ofReal_one]
  have htrace : z + star z = 2 - ((h ^ 2 * K : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z, harmonicPhaseStep, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have hmu : eps * Real.sqrt lam ≤ 2 * Real.sqrt (centeredPhaseRateSq h K) := by
    have hL := Real.sq_sqrt hl.le
    have hQ := Real.sq_sqrt hs
    have hbound : K ≤ 4 * centeredPhaseRateSq h K := by
      unfold centeredPhaseRateSq
      have hle : (1 : ℝ) ≤ 4 * (1 - h ^ 2 * K / 4) := by
        dsimp [K]
        linarith
      nlinarith only [mul_le_mul_of_nonneg_right hle hK.le]
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith only [hbound, hL, hQ, show K = eps ^ 2 * lam from rfl,
      congrArg (fun x : ℝ => eps ^ 2 * x) hL]
  have him : (z - star z).im = 2 * h * Real.sqrt (centeredPhaseRateSq h K) := by
    simp [z, harmonicPhaseStep]
    ring
  have hgap : h * eps * Real.sqrt lam ≤ ‖z - star z‖ := by
    have himle := Complex.abs_im_le_norm (z - star z)
    rw [him, abs_of_nonneg (by positivity)] at himle
    have hu := mul_le_mul_of_nonneg_left hmu hh.le
    linarith only [hu, himle]
  have hu : DrivenMode z (star z) u f := by
    intro k
    rw [htrace]
    exact evolution k
  exact slow_mode_error hr hz (by simpa only [norm_star] using hz) hu hu0 hu1
    hh he (Real.sqrt_pos.2 hl) hM hgap hf ht

end
end C19SchrodingerPoisson
