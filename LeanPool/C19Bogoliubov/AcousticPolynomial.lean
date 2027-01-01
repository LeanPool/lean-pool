/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.Dispersion
public import LeanPool.C19JeansInstability.Threshold

/-! # Exact acoustic determinant of the occupied update -/

@[expose] public section
namespace C19Bogoliubov

open C19Jeans C19Core.CoarseGraining
noncomputable section

/-- Squared χ magnitude of the uniform occupied test. -/
def seed : ℝ := 144

theorem seed_background : Background seed := by
  constructor <;> norm_num [seed, restRate, occupation, calibrationWell]

theorem seed_well_slope : 1 < wellSlope seed := by
  norm_num [seed, wellSlope]

/-- Matter spatial stiffness per unit C19 symbol. -/
def matterStiffness (b : ℝ) : ℝ := gamma*b

/-- Regulator spatial stiffness per unit C19 symbol. -/
def regulatorStiffness (b : ℝ) : ℝ := 2+gamma*occupation b

/-- Square of the mixed phase coefficient per squared spatial symbol. -/
def mixingSquared (b : ℝ) : ℝ := occupation b*b*gamma^2

/-- The radial block determinant on the homogeneous orbit at zero pitch and rate. -/
def radialRest (b : ℝ) : ℝ := 2*occupation b*chiRadial b - 4*occupation b*b

/-- Factor occurring under the odd centered temporal difference. -/
def timeFactor : ℝ := 4/timeStep^2

/-- Matter phase coefficient after dividing out the spatial symbol. -/
def matterGap (b s : ℝ) : ℝ := matterStiffness b-carrierCos b*s

/-- Regulator phase coefficient after dividing out the spatial symbol. -/
def regulatorGap (b s : ℝ) : ℝ := regulatorStiffness b-s

/-- The phase minor with its two factors of the spatial symbol removed. -/
def phaseBlock (b s : ℝ) : ℝ := matterGap b s*regulatorGap b s-mixingSquared b

/-- The term linear in the spatial symbol in the radial minor. -/
def radialLinear (b s : ℝ) : ℝ :=
  2*occupation b*regulatorGap b s + chiRadial b*matterGap b s -
    4*occupation b*b*gamma

/-- Rescaled determinant at spatial symbol `k` and restoring rate `-k*s`. -/
def acoustic (b k s : ℝ) : ℝ :=
  (radialRest b+k*radialLinear b s+k^2*phaseBlock b s)*phaseBlock b s -
    carrierSinSq b*s*(timeFactor-k*s)*(chiRadial b+k*regulatorGap b s)*regulatorGap b s

theorem phase_diagonal_restore (b k s : ℝ) :
    phaseDiagonal b k (-k*s) = k*regulatorGap b s := by
  unfold phaseDiagonal chiSpatial regulatorGap regulatorStiffness
  ring

theorem radial_diagonal_restore (b k s : ℝ) :
    radialDiagonal b k (-k*s) = chiRadial b+k*regulatorGap b s := by
  unfold radialDiagonal chiSpatial regulatorGap regulatorStiffness
  ring

theorem phase_minor_restore (b k s : ℝ) :
    phaseMinor b k (-k*s) = k^2*phaseBlock b s := by
  rw [phaseMinor, phase_diagonal_restore]
  unfold phaseBlock matterGap matterStiffness matterSpatial mixingSquared
  ring

theorem radial_minor_restore (b k s : ℝ) :
    radialMinor b k (-k*s) = radialRest b+k*radialLinear b s+k^2*phaseBlock b s := by
  rw [radialMinor, radial_diagonal_restore]
  unfold radialRest radialLinear phaseBlock matterGap matterStiffness matterSpatial mixingSquared
  ring

/-- Exact factorization of the native characteristic determinant, without division by the pitch. -/
theorem acoustic_native (b k s : ℝ) :
    determinant b k (-k*s) = k^2*acoustic b k s := by
  rw [determinant, radial_minor_restore, phase_minor_restore,
    radial_diagonal_restore, phase_diagonal_restore]
  unfold acoustic timeFactor
  ring

theorem acoustic_continuous_space (b s : ℝ) : Continuous (fun k => acoustic b k s) := by
  unfold acoustic
  fun_prop

theorem acoustic_continuous_rate (b k : ℝ) : Continuous (acoustic b k) := by
  unfold acoustic radialLinear phaseBlock matterGap regulatorGap
  fun_prop

/-- The effective inertia in the slow, coupled phase equations. -/
def effectiveInertia (b : ℝ) : ℝ :=
  carrierCos b + carrierSinSq b*timeFactor*chiRadial b/radialRest b

/-- Linear coefficient with its sign reversed in the limiting quadratic. -/
def linearCoefficient (b : ℝ) : ℝ := effectiveInertia b*regulatorStiffness b+matterStiffness b

/-- The limiting, coupled acoustic characteristic polynomial. -/
def acousticLimit (b s : ℝ) : ℝ :=
  (matterStiffness b-effectiveInertia b*s)*(regulatorStiffness b-s)-mixingSquared b

theorem radial_rest_identity (b : ℝ) :
    radialRest b = 4*occupation b*b*(wellSlope b-1) := by
  unfold radialRest chiRadial
  ring

theorem seed_rest_positive : 0 < radialRest seed := by
  rw [radial_rest_identity]
  have h := seed_background
  have ha := occupation_pos h.belowVacuum
  have hw := seed_well_slope
  positivity [h.positive, sub_pos.mpr hw]

theorem effective_inertia_positive : 0 < effectiveInertia seed := by
  have hc : 0 < carrierCos seed := by linarith [carrier_cos_lower seed_background]
  have hs : 0 ≤ carrierSinSq seed := by rw [← carrier_im_sq seed_background]; positivity
  have hr := seed_rest_positive
  have hd := chi_radial_nonnegative seed_background
  unfold effectiveInertia timeFactor
  positivity

theorem acoustic_at_zero {b : ℝ} (h : radialRest b ≠ 0) (s : ℝ) :
    acoustic b 0 s = radialRest b*acousticLimit b s := by
  unfold acoustic acousticLimit effectiveInertia phaseBlock matterGap regulatorGap
  field_simp [h]
  ring

theorem limiting_difference (b x y : ℝ) :
    acousticLimit b x - acousticLimit b y =
      (x-y)*(effectiveInertia b*(x+y)-linearCoefficient b) := by
  unfold acousticLimit linearCoefficient
  ring

end
end C19Bogoliubov
