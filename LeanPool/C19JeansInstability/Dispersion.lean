/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.Ripple

/-! # The centered dispersion determinant -/
@[expose] public section
namespace C19Jeans

open C19Core.CoarseGraining
noncomputable section

/-- Real part of one matter-carrier step. -/
def carrierCos (b : ℝ) : ℝ := 1 - timeStep^2 * restRate b / 2
/-- Squared imaginary part of one matter-carrier step. -/
def carrierSinSq (b : ℝ) : ℝ := timeStep^2 * centeredPhaseRateSq timeStep (restRate b)

theorem carrier_re (b : ℝ) : (carrier b).re = carrierCos b := rfl

theorem carrier_im_sq {b : ℝ} (hb : Background b) : (carrier b).im^2 = carrierSinSq b := by
  change (timeStep * Real.sqrt (centeredPhaseRateSq timeStep (restRate b)))^2 = _
  rw [mul_pow, Real.sq_sqrt (carrier_stable hb)]
  rfl

/-- Radial regulator coefficient in the temporal eigenmode equation. -/
def radialDiagonal (b k d : ℝ) : ℝ := d + chiSpatial b k + chiRadial b
/-- Phase regulator coefficient in the temporal eigenmode equation. -/
def phaseDiagonal (b k d : ℝ) : ℝ := d + chiSpatial b k

/-- Radial matter coefficient after elimination and multiplication by its regulator diagonal. -/
def radialMinor (b k d : ℝ) : ℝ :=
  (carrierCos b*d + matterSpatial b k + 2*occupation b)*radialDiagonal b k d -
    occupation b*b*(2+gamma*k)^2

/-- Phase matter coefficient after elimination and multiplication by its regulator diagonal. -/
def phaseMinor (b k d : ℝ) : ℝ :=
  (carrierCos b*d + matterSpatial b k)*phaseDiagonal b k d -
    occupation b*b*(gamma*k)^2

/-- Polynomial determinant, retaining the centered time difference of the carrier phase. -/
def determinant (b k d : ℝ) : ℝ :=
  radialMinor b k d * phaseMinor b k d +
    carrierSinSq b * d * (4/timeStep^2+d) * radialDiagonal b k d * phaseDiagonal b k d

theorem realMix_sq {b : ℝ} (hb : Background b) (k : ℝ) :
    realMix b k ^ 2 = occupation b * b * (2+gamma*k)^2 := by
  simp only [realMix, mul_pow, matter_sq hb, chi_sq hb]

theorem phaseMix_sq {b : ℝ} (hb : Background b) (k : ℝ) :
    phaseMix b k ^ 2 = occupation b * b * (gamma*k)^2 := by
  simp only [phaseMix, mul_pow, matter_sq hb, chi_sq hb]

theorem determinant_continuous (b k : ℝ) : Continuous (determinant b k) := by
  unfold determinant radialMinor phaseMinor radialDiagonal phaseDiagonal
  fun_prop

theorem determinant_root {b k l r : ℝ} (hlr : l ≤ r)
    (hl : determinant b k l ≤ 0) (hr : 0 ≤ determinant b k r) :
    ∃ d ∈ Set.Icc l r, determinant b k d = 0 := by
  have hm := intermediate_value_Icc hlr (determinant_continuous b k).continuousOn
  exact hm ⟨hl, hr⟩

theorem long_wave_root :
    ∃ d ∈ Set.Ioo (0 : ℝ) (1 / 2), determinant 289 6 d = 0 := by
  have h₀ : determinant 289 6 0 < 0 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal, phaseDiagonal,
      carrierCos, carrierSinSq, centeredPhaseRateSq, restRate, occupation, calibrationWell,
      matterSpatial, chiSpatial, chiRadial, wellSlope, gamma, timeStep]
  have h₁ : 0 < determinant 289 6 (1 / 2) := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal, phaseDiagonal,
      carrierCos, carrierSinSq, centeredPhaseRateSq, restRate, occupation, calibrationWell,
      matterSpatial, chiSpatial, chiRadial, wellSlope, gamma, timeStep]
  obtain ⟨d, hd, hz⟩ := determinant_root (by norm_num) h₀.le h₁.le
  exact ⟨d, ⟨lt_of_le_of_ne hd.1 (by rintro rfl; exact h₀.ne hz),
    lt_of_le_of_ne hd.2 (by rintro rfl; exact h₁.ne hz.symm)⟩, hz⟩

theorem short_wave_root :
    ∃ d ∈ Set.Ioo (-(1 / 2) : ℝ) 0, determinant 289 12 d = 0 := by
  have h₀ : determinant 289 12 (-(1 / 2)) < 0 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal, phaseDiagonal,
      carrierCos, carrierSinSq, centeredPhaseRateSq, restRate, occupation, calibrationWell,
      matterSpatial, chiSpatial, chiRadial, wellSlope, gamma, timeStep]
  have h₁ : 0 < determinant 289 12 0 := by
    norm_num [determinant, radialMinor, phaseMinor, radialDiagonal, phaseDiagonal,
      carrierCos, carrierSinSq, centeredPhaseRateSq, restRate, occupation, calibrationWell,
      matterSpatial, chiSpatial, chiRadial, wellSlope, gamma, timeStep]
  obtain ⟨d, hd, hz⟩ := determinant_root (by norm_num) h₀.le h₁.le
  exact ⟨d, ⟨lt_of_le_of_ne hd.1 (by rintro rfl; exact h₀.ne hz),
    lt_of_le_of_ne hd.2 (by rintro rfl; exact h₁.ne hz.symm)⟩, hz⟩

theorem seed_nonsingular {k d : ℝ} (hk : k = 6 ∨ k = 12)
    (hd : -(1 / 2 : ℝ) ≤ d) :
    0 < radialDiagonal 289 k d ∧ 0 < phaseDiagonal 289 k d ∧ 0 < phaseMinor 289 k d := by
  rcases hk with rfl | rfl
  all_goals
    have hsq : 0 ≤ (d + 1 / 2)^2 := sq_nonneg _
    unfold phaseMinor radialDiagonal phaseDiagonal
    norm_num [chiSpatial, chiRadial, wellSlope, carrierCos, matterSpatial,
      timeStep, gamma, restRate, occupation, calibrationWell]
    constructor
    · linarith
    constructor
    · linarith
    · nlinarith only [hd, hsq]

end
end C19Jeans
