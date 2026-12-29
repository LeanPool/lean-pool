/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.TwoModes

/-! # A C19 periodic pair and the full action readout -/

@[expose] public section

namespace C19SpeedLimit

open C19Core.CoarseGraining LeanDirac LeanGauge Complex

noncomputable section

/-- Period four keeps positive and negative one-step neighbors distinct. -/
abbrev Cell := PeriodicCubicSite 4

/-- The C19 spatial rate of the period-four axis wave. -/
def waveRate : ℝ := 24

theorem wave_stencil (x : Cell) :
    spectralRulerForce (periodicC19Geometry 4) (axisWave 4) x =
      -(waveRate : ℂ) * axisWave 4 x := by
  have he : axisAngle 4 = Real.pi / 2 := by unfold axisAngle; ring
  simpa [he, axisStencilRate, waveRate, Complex.real_smul] using axisWave_stencil 4 x

/-- The two polarizations of the native matter field are read with their
ordinary complex inner product at a site. Unit spatial character and
orthogonal polarizations make the same normalized overlap at every site. -/
def matterOverlap (a b : State Cell) (x : Cell) : ℂ :=
  ∑ j : Fin 3, star (a.psi x j) * b.psi x j

theorem overlap_layer (a b c d r s : ℂ) (x : Cell) :
    matterOverlap (stateOfLayer (calibrationLayer (axisWave 4) a b r))
      (stateOfLayer (calibrationLayer (axisWave 4) c d s)) x =
        star a * c + star b * d := by
  have hw : axisWave 4 x * star (axisWave 4 x) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, axisWave_norm, ofReal_one]
  simp only [matterOverlap, Fin.sum_univ_three, stateOfLayer, calibrationLayer,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    star_zero, zero_mul, zero_add]
  change star a * c + star (b * axisWave 4 x) * (d * axisWave 4 x) = _
  rw [star_mul]
  rw [show star (axisWave 4 x) * star b * (d * axisWave 4 x) =
    (star b * d) * (axisWave 4 x * star (axisWave 4 x)) by ring, hw, mul_one]

/-- The exact full action has both matter polarizations occupied, with both
initial intensities equal to 1/2 and background χ density 19². -/
def occupied (h : ℝ) (n : ℕ) : State Cell :=
  calibrationHistory (axisWave 4) (1 / 2) (1 / 2) 361 waveRate h n

theorem occupied_clock_rate : clockRate (1/2) (1/2) 361 = 362 := by norm_num [clockRate]

theorem occupied_wave_rate : rulerRate (1/2) (1/2) 361 waveRate = 386 := by
  norm_num [rulerRate, clockRate, waveRate]

theorem occupied_chi_rate : calibrationChiRate (1/2) (1/2) 361 waveRate = 373/361 := by
  norm_num [calibrationChiRate, calibrationWell, waveRate]

theorem small_step_stable {h K : ℝ} (hh : 0 ≤ h) (hmax : h ≤ 1 / 18)
    (hK : 0 ≤ K) (hcap : K ≤ 386) : h ^ 2 * K < 4 := by
  have hsq : h ^ 2 ≤ (1 / 18 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmax) (show 0 ≤ 1 / 18 + h by positivity)]
  calc
    h ^ 2 * K ≤ (1 / 18 : ℝ)^2 * 386 := mul_le_mul hsq hcap hK (by positivity)
    _ < 4 := by norm_num

/-- This is the unmodified nonlinear two-field update, including the χ phase
load in the original `calibrationChiRate`, at every committed layer. -/
theorem occupied_exact_step {h : ℝ} (hh : 0 ≤ h) (hmax : h ≤ 1 / 18) (n : ℕ) :
    LeanGauge.advance h (c19Bond (periodicC19Geometry 4))
      (occupied h n) (occupied h (n + 1)) = occupied h (n + 2) := by
  apply calibration_exact (periodicC19Geometry 4) (axisWave 4) _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) (axisWave_norm 4) wave_stencil
  · rw [occupied_clock_rate]
    exact centeredRate_nonneg (by norm_num)
      (small_step_stable hh hmax (by norm_num) (by norm_num)).le
  · rw [occupied_wave_rate]
    exact centeredRate_nonneg (by norm_num) (small_step_stable hh hmax (by norm_num) le_rfl).le
  · rw [occupied_chi_rate]
    exact centeredRate_nonneg (by norm_num)
      (small_step_stable hh hmax (by norm_num) (by norm_num)).le

theorem occupied_overlap (h : ℝ) (n : ℕ) (x : Cell) :
    matterOverlap (occupied h 0) (occupied h n) x =
      tickOverlap h (twoRates 362 386) twoAmplitudes n := by
  simp only [occupied, calibrationHistory, overlap_layer, occupied_clock_rate, occupied_wave_rate,
    clockAmplitude, tickOverlap, Fin.sum_univ_two, modeAt, twoRates, twoAmplitudes,
    Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, one_mul]

/-- The finite-amplitude C19 action also reaches orthogonality at its
branch-specific speed limit. Both fields follow the exact recurrence. -/
theorem occupied_first_saturating_tick :
    ∃ h ∈ Set.Ioo (0 : ℝ) (1 / 18),
      (∀ n, LeanGauge.advance h (c19Bond (periodicC19Geometry 4)) (occupied h n)
        (occupied h (n + 1)) = occupied h (n + 2)) ∧
      (∀ x, matterOverlap (occupied h 0) (occupied h 128) x = 0) ∧
      (128 : ℝ) * h * Real.sqrt
        (variance equalWeight (twoRates (frequency h 362) (frequency h 386))) = Real.pi / 2 ∧
      ∀ m : ℕ, m < 128 → ∀ x, matterOverlap (occupied h 0) (occupied h m) x ≠ 0 := by
  obtain ⟨h, hh, hg⟩ := exists_step_for_gap (A := 362) (B := 386) (H := 1/18)
    (gap := Real.pi / 128) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by linarith [Real.pi_le_four])
  have hhalf : (128 : ℝ) * (tickAngle h 386 - tickAngle h 362) = Real.pi := by rw [hg]; ring
  have hcap := small_step_stable hh.1.le hh.2.le (K := 386) (by norm_num) le_rfl
  obtain ⟨hz, hmt, hearly⟩ := twoMode_tick_saturation hh.1
    (by norm_num : (0 : ℝ) ≤ 362) (by norm_num : (362 : ℝ) ≤ 386) hcap.le hhalf
  have hf : (fun j => frequency h (twoRates 362 386 j)) =
      twoRates (frequency h 362) (frequency h 386) := by
    funext j
    fin_cases j <;> rfl
  rw [hf] at hmt
  exact ⟨h, hh, occupied_exact_step hh.1.le hh.2.le,
    fun x => (occupied_overlap h 128 x).trans hz, hmt,
    fun m hm x hx => hearly m hm ((occupied_overlap h m x).symm.trans hx)⟩

end

end C19SpeedLimit
