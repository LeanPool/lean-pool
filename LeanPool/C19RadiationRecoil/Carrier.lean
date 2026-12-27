/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.Launch
public import LeanPool.C19Maxwell.Corkscrew

/-! # Identification with the Maxwell carrier -/

@[expose] public section
namespace RadiationPressure

open LeanDirac C19Core.CoarseGraining Complex
noncomputable section

/-- Phase of the leading illuminated plane in the newer committed layer. -/
def launchAngle : ℝ := -Real.arccos (5 / 13)
/-- Positive temporal phase advance fixed by the native axial dispersion. -/
def phaseAdvance : ℝ := Real.arccos clockCos

theorem phaseAdvance_pos : 0 < phaseAdvance := by
  unfold phaseAdvance
  exact Real.arccos_pos.mpr (by norm_num)

theorem phaseAdvance_cos : Real.cos phaseAdvance = clockCos :=
  Real.cos_arccos (by norm_num) (by norm_num)

theorem phaseAdvance_sin : Real.sin phaseAdvance = clockSin := by
  unfold phaseAdvance
  rw [Real.sin_arccos]
  have h : ((1 : ℝ) - clockCos ^ 2) = clockSin ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

theorem launchAngle_cos : Real.cos launchAngle = 5 / 13 := by
  unfold launchAngle
  rw [Real.cos_neg, Real.cos_arccos (by norm_num) (by norm_num)]

theorem launchAngle_sin : Real.sin launchAngle = -(12 / 13) := by
  unfold launchAngle
  rw [Real.sin_neg, Real.sin_arccos]
  have h : ((1 : ℝ) - (5 / 13 : ℝ) ^ 2) = (12 / 13 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- These are the time and space phases of the existing four-face C19 carrier. -/
theorem carrier_dispersion :
    1 - Real.cos phaseAdvance = 12 * dt ^ 2 * (1 - Real.cos (Real.pi / 2)) := by
  rw [phaseAdvance_cos, dt_sq, Real.cos_pi_div_two]
  norm_num

theorem certified_carrier (n : ℕ) :
    let q := LeanEinstein.Corkscrew.history amplitude 1 radius (Real.pi / 2) phaseAdvance
    LeanEinstein.EulerStepForSitePotential
      (LeanEinstein.Stage1.incidentPotential Stage1Native.SharedAction.infiniteGeometry)
      1 dt (q n) (q (n + 1)) (q (n + 2)) :=
  LeanEinstein.Corkscrew.free_wave amplitude 1 radius (Real.pi / 2) phaseAdvance dt
    (by norm_num) (by norm_num) carrier_dispersion n

/-- Direct sample equality to the imported Maxwell carrier, with a constant
phase offset and a mask comprising planes -2 and -1. -/
theorem maskSamples_are_corkscrew (old forward : Bool) (j : Fin 2) :
    let signed := if forward then (1 : ℝ) else -1
    chiSample true signed old (-(j.val : Plane) - 1) =
      LeanEinstein.Corkscrew.field amplitude 1 radius
        (launchAngle - (j.val : ℝ) * (Real.pi / 2) + if old then signed * phaseAdvance else 0) := by
  cases old <;> cases forward <;> fin_cases j <;> funext a <;> fin_cases a <;>
    norm_num [chiSample, maskSample, vec, LeanEinstein.Corkscrew.field,
      Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, launchAngle_cos, launchAngle_sin,
      phaseAdvance_cos, phaseAdvance_sin, Real.sin_neg, Real.cos_neg, -Complex.ofReal_cos,
      -Complex.ofReal_sin] <;>
    norm_num [show (2 : Plane) ≠ 1 by decide]

end
end RadiationPressure
