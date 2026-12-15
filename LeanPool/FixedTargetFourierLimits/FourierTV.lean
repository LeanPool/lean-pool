/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.PMFFourierRecursion
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic

/-! FourierTV for the selected C153 scope. -/

@[expose] public section

noncomputable section

open MeasureTheory
open C153.PMFFourierRecursion

namespace C153.FourierTV

/-- The ordinary total variation distance of two countable integer laws,
written as half their point-mass L1 distance. -/
def tvDistance (p r : PMF ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑' x : ℤ, |(p x).toReal - (r x).toReal|

private theorem summable_mass (p : PMF ℤ) :
    Summable (fun x : ℤ => (p x).toReal) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

/-- A unit complex number raised to integer powers is integrable under any integer PMF. -/
theorem integrable_zpow (p : PMF ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    Integrable (fun x : ℤ => z ^ x) p.toMeasure := by
  apply Integrable.of_bound
    (measurable_of_countable (fun x : ℤ => z ^ x)).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun x => by simp [norm_zpow, hz])

private theorem pmfFourier_eq_tsum (p : PMF ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    pmfFourier p z = ∑' x : ℤ, ((p x).toReal : ℂ) * z ^ x := by
  unfold pmfFourier
  rw [PMF.integral_eq_tsum p _ (integrable_zpow p z hz)]
  simp

private theorem summable_weighted (p : PMF ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    Summable (fun x : ℤ => ((p x).toReal : ℂ) * z ^ x) := by
  apply Summable.of_norm_bounded (summable_mass p)
  intro x
  simp [norm_zpow, hz]

private theorem summable_abs_mass_diff (p r : PMF ℤ) :
    Summable (fun x : ℤ => |(p x).toReal - (r x).toReal|) := by
  apply Summable.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_)
    ((summable_mass p).add (summable_mass r))
  have hp : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
  have hr : 0 ≤ (r x).toReal := ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A unit-circle Fourier discrepancy of integer PMFs is bounded by twice
the ordinary total variation distance. -/
theorem fourier_diff_le_two_tv (p r : PMF ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖pmfFourier p z - pmfFourier r z‖ ≤ 2 * tvDistance p r := by
  have hp := summable_weighted p z hz
  have hr := summable_weighted r z hz
  have hdiff : Summable (fun x : ℤ =>
      (((p x).toReal - (r x).toReal : ℝ) : ℂ) * z ^ x) := by
    convert hp.sub hr using 1
    ext x
    push_cast
    ring
  have hnorm : ∀ x : ℤ,
      ‖((((p x).toReal - (r x).toReal : ℝ) : ℂ) * z ^ x)‖ =
        |(p x).toReal - (r x).toReal| := by
    intro x
    calc
      ‖((((p x).toReal - (r x).toReal : ℝ) : ℂ) * z ^ x)‖ =
          ‖(((p x).toReal - (r x).toReal : ℝ) : ℂ)‖ := by
        simp [norm_zpow, hz]
      _ = |(p x).toReal - (r x).toReal| := by
        simpa only [Complex.ofReal_sub, Real.norm_eq_abs] using
          (Complex.norm_real ((p x).toReal - (r x).toReal))
  have hs : Summable (fun x : ℤ =>
      ‖((((p x).toReal - (r x).toReal : ℝ) : ℂ) * z ^ x)‖) := by
    simpa only [hnorm] using summable_abs_mass_diff p r
  calc
    ‖pmfFourier p z - pmfFourier r z‖ =
        ‖∑' x : ℤ, ((((p x).toReal - (r x).toReal : ℝ) : ℂ) * z ^ x)‖ := by
          rw [pmfFourier_eq_tsum p z hz, pmfFourier_eq_tsum r z hz,
            ← Summable.tsum_sub hp hr]
          congr 1
          apply tsum_congr
          intro x
          push_cast
          ring
    _ ≤ ∑' x : ℤ,
        ‖((((p x).toReal - (r x).toReal : ℝ) : ℂ) * z ^ x)‖ :=
      norm_tsum_le_tsum_norm hs
    _ = ∑' x : ℤ, |(p x).toReal - (r x).toReal| := by
      apply tsum_congr
      exact hnorm
    _ = 2 * tvDistance p r := by dsimp [tvDistance]; ring


end C153.FourierTV
