/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153PreparedRingMixture
public import LeanPool.FixedTargetFourierLimits.C153PoissonSmoothing
public import LeanPool.FixedTargetFourierLimits.FourierTV

/-! The exact PMF-to-smoothing link for the C153 autonomous ring. -/

@[expose] public section

noncomputable section

namespace C153.PreparedRing

open C153.FourierTV C153.IntegerSmoothing C153.NoisyTargetPMF C153.PhysicalTimeK
open scoped lp

private theorem integerPoissonLaw_mass_eq (t : NNReal) (x : ℤ) :
    (integerPoissonLaw t x).toReal = poisson t x := by
  rw [integerPoissonLaw_toReal]
  cases x with
  | ofNat k => rfl
  | negSucc k => rfl

/-- The noisy-shift target at time `n` is the Skellam smoothing kernel
translated by the deterministic target displacement `n`. -/
theorem noisyShiftLaw_mass_eq_shift_skellam (D : ℝ) (hD : 0 ≤ D) (n : ℕ) (x : ℤ) :
    (noisyShiftLaw D hD n x).toReal = shift (n : ℤ) (skellam (noiseRate D hD n)) x := by
  rw [noisyShiftLaw_toReal_convolution, shift_skellam_apply]
  simp only [integerPoissonLaw_mass_eq]

/-- The real mass sequence of the centered Poisson wrap defect sums to one. -/
theorem roundingDefectLaw_mass_hasSum_one {q : ℕ} (hq : 0 < q) (n : ℕ) :
    HasSum (fun a : ℤ => (roundingDefectLaw hq n a).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (roundingDefectLaw hq n).tsum_coe_ne_top
  rwa [← ENNReal.tsum_toReal_eq (f := roundingDefectLaw hq n)
    (PMF.apply_ne_top _), PMF.tsum_coe, ENNReal.toReal_one] at h

/-- The TV distance of the genuine clock and target laws is the smoothing
distance of the shifted Skellam mass and its centered Poisson-wrap mixture. -/
theorem physicalTimeLaw_tv_eq_skellam_mixture {q : ℕ} (hq : 0 < q) (D : ℝ)
    (hD : 0 ≤ D) (n : ℕ) :
    tvDistance (physicalTimeLaw (model hq D hD) n) (noisyShiftLaw D hD n) =
      tv (mix (fun a : ℤ => (roundingDefectLaw hq n a).toReal)
        (shift (n : ℤ) (skellam (noiseRate D hD n))))
        (shift (n : ℤ) (skellam (noiseRate D hD n))) := by
  have hμ : Summable (fun a : ℤ => ‖(roundingDefectLaw hq n a).toReal‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
      (roundingDefectLaw_mass_hasSum_one hq n).summable
  have hp (x : ℤ) : (physicalTimeLaw (model hq D hD) n x).toReal =
      mix (fun a : ℤ => (roundingDefectLaw hq n a).toReal)
        (shift (n : ℤ) (skellam (noiseRate D hD n))) x := by
    rw [mix_apply _ _ _ hμ, physicalTimeLaw_toReal_defect_mixture]
    simp only [noisyShiftLaw_mass_eq_shift_skellam]
  rw [tvDistance, tv_eq_tsum_abs]
  simp only [hp, noisyShiftLaw_mass_eq_shift_skellam]
  ring


end C153.PreparedRing
