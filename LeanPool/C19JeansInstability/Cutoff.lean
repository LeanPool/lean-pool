/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.Dispersion

/-! # Static threshold and its cold, resolved limit -/
@[expose] public section
namespace C19Jeans

open C19Core.CoarseGraining
noncomputable section

/-- Coefficient of the first power of the spatial symbol in the cutoff polynomial. -/
def cutoffLinear (b : ℝ) : ℝ :=
  2*gamma*b^2*wellSlope b + 2*occupation b*(2+gamma*occupation b) -
    4*gamma*occupation b*b

/-- Static radial minor whose sign detects the real growing branch. -/
def cutoffPolynomial (b k : ℝ) : ℝ :=
  (2*gamma*b)*k^2 + cutoffLinear b*k + 4*occupation b*b*(wellSlope b-1)

theorem radial_minor_static (b k : ℝ) :
    radialMinor b k 0 = cutoffPolynomial b k := by
  unfold radialMinor radialDiagonal cutoffPolynomial cutoffLinear matterSpatial chiSpatial chiRadial
  ring

theorem phase_minor_static (b k : ℝ) :
    phaseMinor b k 0 = 2*gamma*b*k^2 := by
  unfold phaseMinor phaseDiagonal matterSpatial chiSpatial
  ring

theorem determinant_static (b k : ℝ) :
    determinant b k 0 = cutoffPolynomial b k * (2*gamma*b*k^2) := by
  rw [determinant, radial_minor_static, phase_minor_static]
  ring

private theorem cutoff_quadratic_pos {b : ℝ} (hb : Background b) : 0 < 2 * gamma * b := by
  unfold gamma
  positivity [hb.positive]

private theorem cutoff_constant_neg {b : ℝ} (hb : Background b) (hs : wellSlope b < 1) :
    4 * occupation b * b * (wellSlope b - 1) < 0 :=
  mul_neg_of_pos_of_neg (by positivity [occupation_pos hb.belowVacuum, hb.positive])
    (sub_neg.mpr hs)

/-- Factoring out a root leaves the sum of the two arguments weighted by the quadratic
coefficient, plus the linear coefficient. -/
theorem cutoff_factorization {b k : ℝ} (hroot : cutoffPolynomial b k = 0) (s : ℝ) :
    cutoffPolynomial b s = (s - k) * (2 * gamma * b * (s + k) + cutoffLinear b) := by
  unfold cutoffPolynomial at hroot ⊢
  linear_combination hroot

/-- At a positive root on a subcritical background, the remaining factor is positive for
every nonnegative argument. -/
theorem cutoff_factor_pos {b k s : ℝ} (hb : Background b) (hs : wellSlope b < 1)
    (hk : 0 < k) (hroot : cutoffPolynomial b k = 0) (hs₀ : 0 ≤ s) :
    0 < 2 * gamma * b * (s + k) + cutoffLinear b := by
  have root_factor : k * (2 * gamma * b * k + cutoffLinear b) =
      -(4 * occupation b * b * (wellSlope b - 1)) := by
    unfold cutoffPolynomial at hroot
    linear_combination hroot
  have factor_at_zero : 0 < 2 * gamma * b * k + cutoffLinear b := by
    apply pos_of_mul_pos_left _ hk.le
    rw [mul_comm, root_factor]
    exact neg_pos.mpr (cutoff_constant_neg hb hs)
  rw [mul_add, add_assoc]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (cutoff_quadratic_pos hb).le hs₀) factor_at_zero

theorem cutoff_exists_unique {b : ℝ} (hb : Background b) (hs : wellSlope b < 1) :
    ∃! k : ℝ, 0 < k ∧ cutoffPolynomial b k = 0 := by
  let a := 2*gamma*b
  let l := cutoffLinear b
  let c := 4*occupation b*b*(wellSlope b-1)
  have ha : 0 < a := cutoff_quadratic_pos hb
  have hc : c < 0 := cutoff_constant_neg hb hs
  let Δ := l^2-4*a*c
  have hdisc : l^2 < Δ := by dsimp [Δ]; nlinarith [mul_neg_of_pos_of_neg ha hc]
  have hsqrt : |l| < Real.sqrt Δ := by
    have hΔ : 0 ≤ Δ := le_trans (sq_nonneg l) hdisc.le
    have h := Real.sq_sqrt hΔ
    have h' := sq_abs l
    by_contra! hbad
    have hm := mul_nonneg (sub_nonneg.mpr hbad)
      (add_nonneg (abs_nonneg l) (Real.sqrt_nonneg Δ))
    nlinarith
  let k := (-l+Real.sqrt Δ)/(2*a)
  have hk : 0 < k := by
    unfold k
    apply div_pos _ (by positivity)
    linarith [lt_of_le_of_lt (le_abs_self l) hsqrt]
  have hd : 2*a*k + l = Real.sqrt Δ := by
    dsimp [k]
    field_simp [ne_of_gt ha]
    ring
  have hf : cutoffPolynomial b k = 0 := by
    change a*k^2 + l*k + c = 0
    have hh := Real.sq_sqrt (le_trans (sq_nonneg l) hdisc.le)
    have hh' : (2*a*k+l)^2 = Δ := by rw [hd, hh]
    have hh'' : 4*a*(a*k^2+l*k+c) = 0 := by
      unfold Δ at hh'
      linear_combination hh'
    exact (mul_eq_zero.mp hh'').resolve_left (by positivity)
  refine ⟨k, ⟨hk, hf⟩, ?_⟩
  intro j ⟨hj, hfj⟩
  have factor_pos := cutoff_factor_pos hb hs hk hf hj.le
  rw [cutoff_factorization hf, mul_eq_zero_iff_right factor_pos.ne'] at hfj
  exact sub_eq_zero.mp hfj

theorem cutoff_sign {b k : ℝ} (hb : Background b) (hs : wellSlope b < 1)
    (hk : 0 < k) (hroot : cutoffPolynomial b k = 0) {s : ℝ} (hs₀ : 0 < s) :
    0 < cutoffPolynomial b s ↔ k < s := by
  rw [cutoff_factorization hroot,
    mul_pos_iff_of_pos_right (cutoff_factor_pos hb hs hk hroot hs₀.le), sub_pos]

/-- Resolve the real positive distance below the vacuum without a fractional power. -/
def coldScale : ℝ := Real.sqrt (3 /(19:ℝ)^8)

theorem coldScale_pos : 0 < coldScale := by unfold coldScale; positivity

/-- Matter amplitude on the weak-occupation family. -/
def coldAmplitude (s : ℝ) : ℝ := coldScale*s^5
/-- Squared regulator amplitude at a quadratic distance below the vacuum. -/
def coldDensity (s : ℝ) : ℝ := 361-s^2

theorem cold_occupation (s : ℝ) : occupation (coldDensity s) = coldAmplitude s ^ 2 := by
  have h : coldScale^2 = 3/(19:ℝ)^8 := Real.sq_sqrt (by positivity)
  unfold occupation calibrationWell coldDensity coldAmplitude
  rw [mul_pow, h]
  ring

/-- The entire weakly occupied family near zero consists of admissible exact backgrounds. -/
theorem cold_background {s : ℝ} (h₀ : 0 < s) (h₁ : s ≤ 1) : Background (coldDensity s) := by
  have hs : s^2 ≤ 1 := pow_le_one₀ h₀.le h₁
  have h₈ : s^8 ≤ 1 := pow_le_one₀ h₀.le h₁
  have hscale : coldScale^2 = 3/(19:ℝ)^8 := Real.sq_sqrt (by positivity)
  have hamp : coldAmplitude s^2 ≤ s^2 := by
    calc
      _ = (3/(19:ℝ)^8)*s^8*s^2 := by
        unfold coldAmplitude
        rw [mul_pow, hscale]
        ring
      _ ≤ 1*1*s^2 := by
        gcongr
        norm_num
      _ = _ := by ring
  constructor
  · unfold coldDensity
    linarith
  · unfold coldDensity
    linarith [sq_pos_of_pos h₀]
  · unfold restRate
    rw [cold_occupation]
    unfold coldDensity
    linarith

/-- Regulator radial diagonal divided by the matter amplitude. -/
def scaledRadial (s k d : ℝ) : ℝ :=
  coldAmplitude s*d + (2+gamma*coldAmplitude s^2)*k +
    (30/(19^8*coldScale))*coldDensity s*s^3

/-- Regulator phase diagonal divided by the matter amplitude. -/
def scaledPhase (s k d : ℝ) : ℝ :=
  coldAmplitude s*d + (2+gamma*coldAmplitude s^2)*k

/-- Radial Schur numerator divided by the square of the matter amplitude. -/
def scaledRadialMinor (s k d : ℝ) : ℝ :=
  (carrierCos (coldDensity s)*coldAmplitude s*d + gamma*coldDensity s*k +
    2*coldAmplitude s)*scaledRadial s k d -
    coldDensity s*(2+gamma*coldAmplitude s*k)^2

/-- Phase Schur numerator divided by the square of the matter amplitude. -/
def scaledPhaseMinor (s k d : ℝ) : ℝ :=
  (carrierCos (coldDensity s)*coldAmplitude s*d + gamma*coldDensity s*k) *
    scaledPhase s k d - coldDensity s*(gamma*coldAmplitude s*k)^2

/-- Continuous extension of the determinant divided by the fourth power of the amplitude. -/
def coldDeterminant (s k d : ℝ) : ℝ :=
  scaledRadialMinor s k d*scaledPhaseMinor s k d +
    carrierSinSq (coldDensity s)*d*(4/timeStep^2+coldAmplitude s^2*d) *
    scaledRadial s k d*scaledPhase s k d

theorem radial_scale (s k d : ℝ) :
    radialDiagonal (coldDensity s) (coldAmplitude s*k) (coldAmplitude s^2*d) =
      coldAmplitude s*scaledRadial s k d := by
  unfold radialDiagonal scaledRadial chiSpatial chiRadial wellSlope
  rw [cold_occupation]
  unfold coldDensity coldAmplitude
  field_simp [coldScale_pos.ne']
  ring

theorem phase_scale (s k d : ℝ) :
    phaseDiagonal (coldDensity s) (coldAmplitude s*k) (coldAmplitude s^2*d) =
      coldAmplitude s*scaledPhase s k d := by
  unfold phaseDiagonal scaledPhase chiSpatial
  rw [cold_occupation]
  ring

theorem cold_determinant_identity (s k d : ℝ) :
    determinant (coldDensity s) (coldAmplitude s*k) (coldAmplitude s^2*d) =
      coldAmplitude s^4*coldDeterminant s k d := by
  unfold determinant radialMinor phaseMinor coldDeterminant scaledRadialMinor scaledPhaseMinor
  rw [radial_scale, phase_scale, cold_occupation]
  unfold matterSpatial
  ring

theorem cold_determinant_continuous (k d : ℝ) : Continuous (fun s => coldDeterminant s k d) := by
  unfold coldDeterminant scaledRadialMinor scaledPhaseMinor scaledRadial scaledPhase
    carrierCos carrierSinSq centeredPhaseRateSq restRate occupation calibrationWell
    coldDensity coldAmplitude
  fun_prop

theorem cold_determinant_zero (k d : ℝ) :
    coldDeterminant 0 k d = 4*k^2*(4*(k^2-361)+1083*d) := by
  norm_num [coldDeterminant, scaledRadialMinor, scaledPhaseMinor, scaledRadial, scaledPhase,
    carrierCos, carrierSinSq, centeredPhaseRateSq, restRate, occupation, calibrationWell,
    coldDensity, coldAmplitude, timeStep, gamma]
  ring

theorem cold_determinant_limit (k d : ℝ) :
    Filter.Tendsto (fun s => coldDeterminant s k d) (nhds 0)
      (nhds (4*k^2*(4*(k^2-361)+1083*d))) := by
  rw [← cold_determinant_zero]
  exact (cold_determinant_continuous k d).continuousAt

end
end C19Jeans
