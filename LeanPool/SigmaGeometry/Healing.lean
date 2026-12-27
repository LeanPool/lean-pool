/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.SigmaGeometry.Obstruction
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sigma geometry: healing-length and sigma readout bounds

The square roots use the declared candidate and the sector tangent
ratio. Exact rational square comparisons enclose both real roots and
separate their scaled readouts under the declared linear convention.
The continuum candidate and the discrete decay-length benchmark are
distinct model inputs.
-/

namespace LeanPool.SigmaGeometry

public section

/-- Candidate healing length pinned to four decimals, as squares:
`0.5619^2 < 6 / 19 < 0.5620^2`. -/
theorem xi_bounds_sq :
    (5619 / 10000 : Rat) * (5619 / 10000) < xiSqCandidate
      ∧ xiSqCandidate < (5620 / 10000 : Rat) * (5620 / 10000) := by
  simp [xiSqCandidate]
  constructor <;> grind

/-- Candidate healing length pinned to five decimals, as squares. -/
theorem xi_bounds_sq_fine :
    (56195 / 100000 : Rat) * (56195 / 100000) < xiSqCandidate
      ∧ xiSqCandidate
        < (56196 / 100000 : Rat) * (56196 / 100000) := by
  simp [xiSqCandidate]
  constructor <;> grind

/-- Tangent healing length pinned to four decimals, as squares:
`0.1823^2 < 12 / 361 < 0.1824^2`. -/
theorem tangent_xi_bounds_sq :
    (1823 / 10000 : Rat) * (1823 / 10000) < tangentRatio
      ∧ tangentRatio < (1824 / 10000 : Rat) * (1824 / 10000) := by
  simp [tangentRatio]
  constructor <;> grind

/-- Tangent healing length pinned to five decimals, as squares. -/
theorem tangent_xi_bounds_sq_fine :
    (18232 / 100000 : Rat) * (18232 / 100000) < tangentRatio
      ∧ tangentRatio
        < (18233 / 100000 : Rat) * (18233 / 100000) := by
  simp [tangentRatio]
  constructor <;> grind

theorem xi_bounds_of_sq_eq {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (xiSqCandidate : ℝ)) :
    5619 / 10000 < xi ∧ xi < 5620 / 10000 := by
  constructor
  · apply (sq_lt_sq₀ (by positivity) hxi).mp
    rw [pow_two, pow_two, h]
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr xi_bounds_sq.1
  · apply (sq_lt_sq₀ hxi (by positivity)).mp
    rw [pow_two, h, pow_two]
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr xi_bounds_sq.2

theorem tangent_xi_bounds_of_sq_eq {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (tangentRatio : ℝ)) :
    1823 / 10000 < xi ∧ xi < 1824 / 10000 := by
  constructor
  · apply (sq_lt_sq₀ (by positivity) hxi).mp
    rw [pow_two, pow_two, h]
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr tangent_xi_bounds_sq.1
  · apply (sq_lt_sq₀ hxi (by positivity)).mp
    rw [pow_two, h, pow_two]
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr tangent_xi_bounds_sq.2

/-- Nonnegative healing length of the declared candidate model. -/
noncomputable def candidateHealingLength : ℝ := Real.sqrt (xiSqCandidate : ℝ)

/-- Nonnegative healing length corresponding to the tangent ratio. -/
noncomputable def tangentHealingLength : ℝ := Real.sqrt (tangentRatio : ℝ)

private theorem candidateHealingLength_mul_self :
    candidateHealingLength * candidateHealingLength = (xiSqCandidate : ℝ) :=
  Real.mul_self_sqrt (by exact_mod_cast xiSqCandidate_pos.le)

private theorem tangentHealingLength_mul_self :
    tangentHealingLength * tangentHealingLength = (tangentRatio : ℝ) :=
  Real.mul_self_sqrt (by norm_num [tangentRatio])

theorem candidate_healing_length_bounds :
    5619 / 10000 < candidateHealingLength ∧ candidateHealingLength < 5620 / 10000 :=
  xi_bounds_of_sq_eq (Real.sqrt_nonneg _) candidateHealingLength_mul_self

theorem tangent_healing_length_bounds :
    1823 / 10000 < tangentHealingLength ∧ tangentHealingLength < 1824 / 10000 :=
  tangent_xi_bounds_of_sq_eq (Real.sqrt_nonneg _) tangentHealingLength_mul_self

/-- Uniqueness: at most one nonnegative healing length has a given
square, so candidate and tangent lengths cannot be confused by a
branch choice. -/
theorem healing_length_unique {xi eta : Rat}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (h : xi * xi = eta * eta) : xi = eta :=
  eq_of_sq_eq_sq_nonneg hxi heta h

/-- Candidate length exceeds tangent length, from the squared
bounds alone: `0.1824 < 0.5619` separates the intervals. -/
theorem tangent_xi_lt_candidate_xi {xiT xiC : ℝ}
    (hT : 0 ≤ xiT) (hC : 0 ≤ xiC)
    (hTeq : xiT * xiT = (tangentRatio : ℝ))
    (hCeq : xiC * xiC = (xiSqCandidate : ℝ)) :
    xiT < xiC := by
  have hGap : (1824 / 10000 : ℝ) < 5619 / 10000 := by norm_num
  exact (tangent_xi_bounds_of_sq_eq hT hTeq).2.trans
    (hGap.trans (xi_bounds_of_sq_eq hC hCeq).1)

/-- Ratio of the lengths, as squares: the candidate-to-tangent
length ratio lies between `3.08` and `3.09`, since its square is
`19 / 2` and `3.08^2 < 19 / 2 < 3.09^2`. -/
theorem length_ratio_bounds_sq :
    (308 / 100 : Rat) * (308 / 100) < 19 / 2
      ∧ (19 : Rat) / 2 < (309 / 100) * (309 / 100) := by
  constructor <;> grind

theorem length_ratio_bounds {ratio : ℝ} (hRatio : 0 ≤ ratio)
    (h : ratio * ratio = 19 / 2) :
    308 / 100 < ratio ∧ ratio < 309 / 100 := by
  constructor
  · apply (sq_lt_sq₀ (by positivity) hRatio).mp
    rw [pow_two, pow_two, h]
    norm_num
  · apply (sq_lt_sq₀ hRatio (by positivity)).mp
    rw [pow_two, h, pow_two]
    norm_num

/-- Definition fence: the discrete decay length on record,
`0.6240377321266803`, is separated from the continuum candidate
`xi < 0.5620`. They are different numbers; a derivation must say
which it produces. -/
theorem discrete_continuum_separated :
    (5620 / 10000 : Rat) < 6240 / 10000 := by grind

theorem discrete_above_candidate_xi {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (xiSqCandidate : ℝ)) :
    xi < 6240 / 10000 :=
  (xi_bounds_of_sq_eq hxi h).2.trans (by norm_num)

/-! ## Sigma readout intervals -/

/-- Real-valued readout using the same scaling as the rational readout. -/
noncomputable def sigmaReadout (xi : ℝ) : ℝ := (sigmaScaled 1 : ℝ) * xi

private theorem sigmaReadout_strictMono : StrictMono sigmaReadout := by
  intro a b hab
  exact mul_lt_mul_of_pos_left hab (by norm_num [sigmaScaled])

theorem sigma_interval_of_xi_bounds {xi : ℝ}
    (h1 : 5619 / 10000 < xi) (h2 : xi < 5620 / 10000) :
    855 * (5619 / 10000) < sigmaReadout xi
      ∧ sigmaReadout xi < 855 * (5620 / 10000) := by
  constructor
  · have h := sigmaReadout_strictMono h1
    norm_num [sigmaReadout, sigmaScaled] at h ⊢
    exact h
  · have h := sigmaReadout_strictMono h2
    norm_num [sigmaReadout, sigmaScaled] at h ⊢
    exact h

theorem sigma_candidate_interval {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (xiSqCandidate : ℝ)) :
    855 * (5619 / 10000) < sigmaReadout xi
      ∧ sigmaReadout xi < 855 * (5620 / 10000) := by
  obtain ⟨h1, h2⟩ := xi_bounds_of_sq_eq hxi h
  exact sigma_interval_of_xi_bounds h1 h2

theorem sigma_tangent_interval {xi : ℝ} (hxi : 0 ≤ xi)
    (h : xi * xi = (tangentRatio : ℝ)) :
    855 * (1823 / 10000) < sigmaReadout xi
      ∧ sigmaReadout xi < 855 * (1824 / 10000) := by
  obtain ⟨hLower, hUpper⟩ := tangent_xi_bounds_of_sq_eq hxi h
  constructor
  · have h' := sigmaReadout_strictMono hLower
    norm_num [sigmaReadout, sigmaScaled] at h' ⊢
    exact h'
  · have h' := sigmaReadout_strictMono hUpper
    norm_num [sigmaReadout, sigmaScaled] at h' ⊢
    exact h'

/-- The tangent root gives the smaller readout under the declared scaling. -/
theorem sigma_sector_below_candidate :
    sigmaReadout tangentHealingLength < sigmaReadout candidateHealingLength :=
  sigmaReadout_strictMono (tangent_xi_lt_candidate_xi (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) tangentHealingLength_mul_self candidateHealingLength_mul_self)

theorem sigma_intervals_disjoint :
    855 * (1824 / 10000 : Rat) < 855 * (5619 / 10000) := by grind

/-- Sigma readout determines the healing length uniquely in this convention. -/
theorem xi_of_sigmaScaled {xi eta : Rat}
    (h : sigmaScaled xi = sigmaScaled eta) : xi = eta :=
  sigmaScaled_injective h

/-! ## Healing width against a spacing

If a spacing `a` is supplied independently, the healing width
`xi * a` inherits product bounds. The spacing itself is not
supplied by this project; the carbon module states the conditional
spacing candidate and its fence. -/

theorem healing_width_bounds {xi a : ℝ}
    (hxi1 : 5619 / 10000 < xi) (hxi2 : xi < 5620 / 10000)
    (ha1 : 128 / 100 < a) (ha2 : a < 129 / 100) :
    (5619 / 10000) * (128 / 100) < xi * a
      ∧ xi * a < (5620 / 10000) * (129 / 100) := by
  have hPositiveXi : (0 : ℝ) < 5619 / 10000 := by norm_num
  have hPositiveA : (0 : ℝ) < 128 / 100 := by norm_num
  exact ⟨mul_lt_mul hxi1 ha1.le hPositiveA (hPositiveXi.trans hxi1).le,
    mul_lt_mul hxi2 ha2.le (hPositiveA.trans ha1) (by positivity)⟩

theorem healing_width_lt_spacing {xi a : ℝ}
    (hxi : xi < 1) (ha : 0 < a) : xi * a < a := by
  simpa only [one_mul] using mul_lt_mul_of_pos_right hxi ha

theorem healing_width_pos {xi a : ℝ}
    (hxi : 0 < xi) (ha : 0 < a) : 0 < xi * a :=
  mul_pos hxi ha

/-- A nonnegative length undershoots the candidate exactly when its square does. -/
theorem xi_lt_candidate_iff_sq {xi eta : ℝ}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (hetaSq : eta * eta = (xiSqCandidate : ℝ)) :
    xi < eta ↔ xi * xi < (xiSqCandidate : ℝ) := by
  simpa only [pow_two, hetaSq] using (sq_lt_sq₀ hxi heta).symm

theorem xi_gt_candidate_iff_sq {xi eta : ℝ}
    (hxi : 0 ≤ xi) (heta : 0 ≤ eta)
    (hetaSq : eta * eta = (xiSqCandidate : ℝ)) :
    eta < xi ↔ (xiSqCandidate : ℝ) < xi * xi := by
  simpa only [pow_two, hetaSq] using (sq_lt_sq₀ heta hxi).symm

end

end LeanPool.SigmaGeometry
