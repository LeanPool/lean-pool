/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.CriticalMedium

/-! # Quantitative resolved Landau band

These results keep the occupied Bogoliubov dispersion fixed. In particular, the
quartic coefficient is inherited from the action-derived branch, not chosen to
place a receiver crossing. -/

@[expose] public section
namespace C19Landau

open C19Bogoliubov Filter Set
open scoped Topology
noncomputable section


/-- The square of the phase speed is affine in squared wave number. -/
theorem resolved_speed_sq {ξ : ℝ} (hξ : 0 < ξ) :
    (resolvedSpeed ξ)^2 = soundSpeedSq + dispersionCoefficient*ξ^2 := by
  rw [resolved_speed_formula hξ]
  apply Real.sq_sqrt
  have h := bogoliubov_coefficients_positive
  nlinarith [sq_nonneg ξ]

/-- The resolved phase speed is positive at every positive wave number. -/
theorem resolved_speed_positive {ξ : ℝ} (hξ : 0 < ξ) :
    0 < resolvedSpeed ξ := by
  exact lt_trans critical_speed_positive (resolved_speed_strict hξ)

/-- The same occupied dispersion has strictly increasing phase speed in
positive wave number. This distinguishes the unique receiver crossing from
the merely existential supercritical witness. -/
theorem resolved_speed_strictMono_on :
    StrictMonoOn resolvedSpeed (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [resolved_speed_formula hx', resolved_speed_formula hy']
  apply Real.sqrt_lt_sqrt
  · have h := bogoliubov_coefficients_positive
    nlinarith [sq_nonneg x]
  · have hd := bogoliubov_coefficients_positive.2
    have hsq : x^2 < y^2 := by nlinarith
    nlinarith

/-- At a positive wave number the squared speed exceeds the squared
long-wave critical value by exactly the dispersive correction. -/
theorem resolved_speed_gap_sq {ξ : ℝ} (hξ : 0 < ξ) :
    (resolvedSpeed ξ)^2 - criticalSpeed^2 = dispersionCoefficient*ξ^2 := by
  rw [resolved_speed_sq hξ]
  have hc : criticalSpeed^2 = soundSpeedSq := by
    unfold criticalSpeed
    exact Real.sq_sqrt bogoliubov_coefficients_positive.1.le
  rw [hc]
  ring

/-- The excess speed admits an exact rationalized expression. It is
quadratic in pitch rather than a fitted linear correction. -/
theorem resolved_speed_excess {ξ : ℝ} (hξ : 0 < ξ) :
    resolvedSpeed ξ - criticalSpeed =
      dispersionCoefficient*ξ^2 / (resolvedSpeed ξ + criticalSpeed) := by
  have hsum : resolvedSpeed ξ + criticalSpeed ≠ 0 := by
    have h := resolved_speed_positive hξ
    linarith [critical_speed_positive]
  apply (eq_div_iff hsum).2
  nlinarith [resolved_speed_gap_sq hξ]

/-- The exact phase-speed excess is positive and bounded above by its
quadratic numerator divided by the nonzero acoustic speed. -/
theorem resolved_speed_excess_upper {ξ : ℝ} (hξ : 0 < ξ) :
    0 < resolvedSpeed ξ - criticalSpeed ∧
    resolvedSpeed ξ - criticalSpeed <
      dispersionCoefficient*ξ^2 / criticalSpeed := by
  constructor
  · linarith [resolved_speed_strict hξ]
  · rw [resolved_speed_excess hξ]
    have hn : 0 < dispersionCoefficient*ξ^2 :=
      mul_pos bogoliubov_coefficients_positive.2 (sq_pos_of_pos hξ)
    have hc := critical_speed_positive
    have hs := resolved_speed_positive hξ
    apply (div_lt_div_iff₀ (by linarith) hc).2
    nlinarith

/-- A supercritical receiver's crossing wave number is determined by the
native acoustic and dispersive coefficients. -/
def receiverCrossing (v : ℝ) : ℝ :=
  Real.sqrt ((v^2 - soundSpeedSq)/dispersionCoefficient)

/-- The crossing pitch is strictly positive whenever the receiver exceeds
the acoustic threshold. -/
theorem receiver_crossing_positive {v : ℝ} (hv : criticalSpeed < v) :
    0 < receiverCrossing v := by
  unfold receiverCrossing
  apply Real.sqrt_pos.mpr
  have hc : criticalSpeed^2 = soundSpeedSq := by
    unfold criticalSpeed
    exact Real.sq_sqrt bogoliubov_coefficients_positive.1.le
  have hnum : 0 < v^2-soundSpeedSq := by
    rw [← hc]
    nlinarith [critical_speed_positive]
  exact div_pos hnum bogoliubov_coefficients_positive.2

/-- The crossing's square is the ratio of the receiver's excess squared
speed to the exact dispersion coefficient. -/
theorem receiver_crossing_sq {v : ℝ} (hv : criticalSpeed < v) :
    (receiverCrossing v)^2 =
      (v^2-soundSpeedSq)/dispersionCoefficient := by
  unfold receiverCrossing
  exact Real.sq_sqrt (le_of_lt (div_pos (by
    have hc : criticalSpeed^2 = soundSpeedSq := by
      unfold criticalSpeed
      exact Real.sq_sqrt bogoliubov_coefficients_positive.1.le
    rw [← hc]
    nlinarith [critical_speed_positive]) bogoliubov_coefficients_positive.2))

/-- At that pitch the action-derived phase speed equals the receiver speed.
No threshold has been inserted as an independent input. -/
theorem resolved_speed_at_crossing {v : ℝ} (hv : criticalSpeed < v) :
    resolvedSpeed (receiverCrossing v) = v := by
  have hx := receiver_crossing_positive hv
  have hsq := resolved_speed_sq hx
  rw [receiver_crossing_sq hv] at hsq
  have hd := bogoliubov_coefficients_positive.2
  have he : dispersionCoefficient *
      ((v^2-soundSpeedSq)/dispersionCoefficient) = v^2-soundSpeedSq := by
    field_simp
  rw [he] at hsq
  have hp := resolved_speed_positive hx
  nlinarith [critical_speed_positive]

/-- Below the unique crossing the moving receiver sees a negative phase
rate, with zero rate at the crossing. -/
theorem receiver_negative_below_crossing {v ξ : ℝ}
    (hv : criticalSpeed < v) (hξ : 0 < ξ)
    (hbelow : ξ < receiverCrossing v) :
    receiverFrequency v ξ < 0 := by
  rw [receiver_frequency_factor hξ]
  have hs : resolvedSpeed ξ < v := by
    rw [← resolved_speed_at_crossing hv]
    exact resolved_speed_strictMono_on hξ (receiver_crossing_positive hv) hbelow
  exact mul_neg_of_pos_of_neg hξ (sub_neg.mpr hs)

/-- Above the unique crossing the same receiver sees a positive phase
rate. Thus the sign test classifies the entire positive resolved branch. -/
theorem receiver_positive_above_crossing {v ξ : ℝ}
    (hv : criticalSpeed < v) (hξ : receiverCrossing v < ξ) :
    0 < receiverFrequency v ξ := by
  have hξ' : 0 < ξ := lt_trans (receiver_crossing_positive hv) hξ
  rw [receiver_frequency_factor hξ']
  have hs : v < resolvedSpeed ξ := by
    rw [← resolved_speed_at_crossing hv]
    exact resolved_speed_strictMono_on (receiver_crossing_positive hv) hξ' hξ
  exact mul_pos hξ' (sub_pos.mpr hs)

/-- Exactly at the action-derived crossing the moving phase rate vanishes. -/
theorem receiver_zero_at_crossing {v : ℝ} (hv : criticalSpeed < v) :
    receiverFrequency v (receiverCrossing v) = 0 := by
  rw [receiver_frequency_factor (receiver_crossing_positive hv),
    resolved_speed_at_crossing hv, sub_self, mul_zero]

/-- The sign transition is unique: no second positive resolved pitch can
have zero moving phase rate for a fixed supercritical receiver. -/
theorem receiver_zero_unique {v ξ : ℝ}
    (hv : criticalSpeed < v) (hξ : 0 < ξ)
    (hzero : receiverFrequency v ξ = 0) :
    ξ = receiverCrossing v := by
  rcases lt_trichotomy ξ (receiverCrossing v) with hlt | heq | hgt
  · have hneg := receiver_negative_below_crossing hv hξ hlt
    linarith
  · exact heq
  · have hpos := receiver_positive_above_crossing hv hgt
    linarith

end
end C19Landau
