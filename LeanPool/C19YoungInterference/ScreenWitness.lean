/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.LocalDetector

/-! # Nonzero local control on the exact nonlinear V3.7 history -/

@[expose] public section

namespace YoungInterference.ScreenWitness

noncomputable section
open Native Amplitude Stage1Native

/-- Initially quiet sensor one edge-neighbor step from both launch sites. -/
def sensor : Torus 8 := ![0, 0, 1]
/-- First launch site, represented periodically by coordinate minus one. -/
def leftPort : Torus 8 := ![7, 0, 0]
/-- Second launch site on the positive side of the baseline. -/
def rightPort : Torus 8 := ![1, 0, 0]

/-- A unit perturbation confined to the selected cubic site. -/
def point (p : Torus 8) : Scalar 8 := fun x => if x = p then 1 else 0

/-- Two separated point preparations with a selectable sign on the second launch. -/
def shot (s : ℝ) : Scalar 8 := fun x => point leftPort x + s * point rightPort x

private theorem left_edge (d : C19Neighbor) :
    shift sensor d = leftPort ↔ d = 10 := by
  fin_cases d <;> decide

private theorem right_edge (d : C19Neighbor) :
    shift sensor d = rightPort ↔ d = 12 := by
  fin_cases d <;> decide

private theorem sensor_ne_left : sensor ≠ leftPort := by decide
private theorem sensor_ne_right : sensor ≠ rightPort := by decide

@[simp] theorem shot_zero_at_sensor (s : ℝ) : shot s sensor = 0 := by
  simp [shot, point, sensor_ne_left, sensor_ne_right]

theorem spring_to_sensor (s : ℝ) : scalarLap (shot s) sensor = - (1 + s) := by
  have he (d : C19Neighbor) :
      c19Weight d * (shot s sensor - shot s (shift sensor d)) =
        (if d = 10 then -1 else 0) + (if d = 12 then -s else 0) := by
    by_cases hl : d = 10
    · subst d
      simp [shot, point, left_edge, right_edge, sensor_ne_left, sensor_ne_right,
        c19Weight, LeanDirac.c19Weight]
    by_cases hr : d = 12
    · subst d
      simp [shot, point, left_edge, right_edge, sensor_ne_left, sensor_ne_right,
        c19Weight, LeanDirac.c19Weight]
    · simp [shot, point, left_edge, right_edge, sensor_ne_left, sensor_ne_right, hl, hr]
  simp_rw [scalarLap, he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- A new, initially quiet site receives the two identical edge contributions
after one action-derived step. This is an exact finite-strength witness. -/
theorem first_local_arrival (h a s : ℝ) :
    launched h (transverse 0) (transverse (shot s)) a 2 sensor 1 = 2 * h ^ 2 * a * (1 + s) := by
  rw [profile_history]
  simp [history, nextCoordinates, profile, initial, springStep, coefficient, spring_to_sensor]
  simp only [scalarLap, Pi.zero_apply, sub_self, mul_zero, Finset.sum_const_zero]
  ring

theorem live_controls (h a : ℝ) (hh : h ≠ 0) (ha : a ≠ 0) :
    launched h (transverse 0) (transverse (shot 1)) a 2 sensor 1 =
      2 * launched h (transverse 0) (transverse (shot 0)) a 2 sensor 1 ∧
    launched h (transverse 0) (transverse (shot (-1))) a 2 sensor 1 = 0 ∧
    launched h (transverse 0) (transverse (shot 0)) a 2 sensor 1 ≠ 0 := by
  simp only [first_local_arrival]
  constructor
  · ring
  · constructor
    · ring
    · simp [hh, ha]

end
end YoungInterference.ScreenWitness
