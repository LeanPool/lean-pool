/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StandingPhaseLimit

/-! # Combine native tracking with the continuum standing phase -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex
noncomputable section

theorem standing_demodulated_tracking (z w y p q : ℂ) (scale E D : ℝ) (n : ℕ)
    (hs : scale ≠ 0) (hz : ‖z‖ = 1) (hP : ‖p / (scale : ℂ)‖ ≤ 1)
    (hE : ‖(y - w ^ n * p) / (scale : ℂ)‖ ≤ E) (hD : ‖(star z * w) ^ n - q‖ ≤ D) :
    ‖((star z) ^ n * y - q * p) / (scale : ℂ)‖ ≤ E + D := by
  have hsC : (scale : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  have hf : ((star z) ^ n * y - q * p) / (scale : ℂ) =
      (star z) ^ n * ((y - w ^ n * p) / (scale : ℂ)) + ((star z * w) ^ n - q) * (p / (scale : ℂ))
        := by
    rw [mul_pow]
    field_simp [hsC]
    ring
  rw [hf]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_pow, norm_star, hz, one_pow, one_mul, norm_mul]
  exact add_le_add hE ((mul_le_of_le_one_right (norm_nonneg _) hP).trans hD)

end
end C19SchrodingerPoisson
