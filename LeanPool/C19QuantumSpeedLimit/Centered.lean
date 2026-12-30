/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.MandelstamTamm
public import LeanPool.C19Core.Extensions.CoarseGraining.OperationalOrbit

/-! # The positive phase branch of the exact centered update -/

@[expose] public section

namespace C19SpeedLimit

open C19Core.CoarseGraining Complex Finset

noncomputable section

/-- Angle per tick of the core's unit characteristic root. -/
def tickAngle (h K : ℝ) : ℝ := Real.arccos (1 - h ^ 2 * K / 2)

/-- Phase-generator eigenvalue in native inverse time. -/
def frequency (h K : ℝ) : ℝ := tickAngle h K / h

theorem centeredRate_nonneg {h K : ℝ} (hK : 0 ≤ K) (hs : h ^ 2 * K ≤ 4) :
    0 ≤ centeredPhaseRateSq h K :=
  mul_nonneg hK (by linarith)

theorem tickAngle_cos {h K : ℝ} (hK : 0 ≤ K) (hs : h ^ 2 * K ≤ 4) :
    Real.cos (tickAngle h K) = 1 - h ^ 2 * K / 2 := by
  apply Real.cos_arccos <;> nlinarith [mul_nonneg (sq_nonneg h) hK]

theorem core_root_eq_exp {h K : ℝ} (hh : 0 ≤ h) (hK : 0 ≤ K) (hs : h ^ 2 * K ≤ 4) :
    harmonicPhaseStep h K = Complex.exp ((tickAngle h K : ℂ) * I) := by
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simpa [harmonicPhaseStep, Complex.cos_ofReal_re] using (tickAngle_cos hK hs).symm
  · have hrad : 1 - (1 - h ^ 2 * K / 2) ^ 2 = h ^ 2 * centeredPhaseRateSq h K := by
      unfold centeredPhaseRateSq
      ring
    simp [harmonicPhaseStep, tickAngle, Real.sin_arccos, hrad,
      Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]

variable {ι : Type*} [Fintype ι]

/-- Exact per-mode amplitude on a committed layer. -/
def modeAt (h : ℝ) (K : ι → ℝ) (a : ι → ℂ) (n : ℕ) (j : ι) : ℂ :=
  harmonicPhaseStep h (K j) ^ n * a j

/-- Direct modal overlap, using the same fixed mode normalization at each tick. -/
def tickOverlap (h : ℝ) (K : ι → ℝ) (a : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ j, star (a j) * modeAt h K a n j

omit [Fintype ι] in theorem mode_weight_conserved (h : ℝ) (K : ι → ℝ) (a : ι → ℂ) (n : ℕ) (j : ι)
    (hK : 0 ≤ K j) (hs : h ^ 2 * K j ≤ 4) :
    normSq (modeAt h K a n j) = normSq (a j) := by
  simp [modeAt, map_pow, (harmonicPhaseStep_laws h (K j) (centeredRate_nonneg hK hs)).1]

omit [Fintype ι] in theorem mode_recurrence (h : ℝ) (K : ι → ℝ) (a : ι → ℂ) (n : ℕ) (j : ι)
    (hK : 0 ≤ K j) (hs : h ^ 2 * K j ≤ 4) :
    modeAt h K a (n + 2) j =
      ((2 - h ^ 2 * K j : ℝ) : ℂ) * modeAt h K a (n + 1) j - modeAt h K a n j := by
  simp only [modeAt, pow_add, pow_one]
  rw [(harmonicPhaseStep_laws h (K j) (centeredRate_nonneg hK hs)).2]
  ring

theorem tick_overlap_eq (h : ℝ) (K : ι → ℝ) (a : ι → ℂ) (n : ℕ)
    (hh : 0 < h) (hK : ∀ j, 0 ≤ K j) (hs : ∀ j, h ^ 2 * K j ≤ 4) :
    tickOverlap h K a n =
      overlap (fun j => normSq (a j)) (fun j => frequency h (K j)) ((n : ℝ) * h) := by
  unfold tickOverlap overlap
  apply Finset.sum_congr rfl
  intro j _
  unfold modeAt
  rw [core_root_eq_exp hh.le (hK j) (hs j), ← Complex.exp_natCast_mul]
  have hphase : (n : ℝ) * h * frequency h (K j) = n * tickAngle h (K j) := by
    unfold frequency
    field_simp
  rw [hphase]
  push_cast
  rw [show star (a j) * (Complex.exp ((n : ℂ) * ((tickAngle h (K j) : ℂ) * I)) * a j) =
    (a j * star (a j)) * Complex.exp (((n : ℂ) * (tickAngle h (K j) : ℂ)) * I) by
      rw [mul_assoc (n : ℂ)]; ac_rfl]
  rw [← starRingEnd_apply, Complex.mul_conj]

/-- Mandelstam–Tamm in native coordinate time, on actual centered ticks. -/
theorem centered_mandelstam_tamm (h : ℝ) (K : ι → ℝ) (a : ι → ℂ) (n : ℕ)
    (hh : 0 < h) (hK : ∀ j, 0 ≤ K j) (hs : ∀ j, h ^ 2 * K j ≤ 4)
    (ha : ∑ j, normSq (a j) = 1) (hz : tickOverlap h K a n = 0) :
    Real.pi / 2 ≤ ((n : ℝ) * h) *
      Real.sqrt (variance (fun j => normSq (a j)) (fun j => frequency h (K j))) := by
  rw [tick_overlap_eq h K a n hh hK hs] at hz
  exact mandelstam_tamm _ _ _ (fun j => normSq_nonneg _) ha (by positivity) hz

end

end C19SpeedLimit
