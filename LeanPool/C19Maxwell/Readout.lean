/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.Carrier

/-! Real part of the native face observations. The macroscopic phase is
k dot x minus frequency times t. All three spatial differences are taken
before passing to the limit. No transverse projection is used. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology
open LeanDirac (latticePhase)

/-- Oriented cross product in the face frame. -/
def cross3 (x y : V) : V :=
  ![x 1*y 2 - x 2*y 1, x 2*y 0 - x 0*y 2, x 0*y 1 - x 1*y 0]

/-- Antisymmetric components of an array of face differences. -/
def spin (a : Fin 3 → V) : V :=
  ![a 1 2-a 2 1, a 2 0-a 0 2, a 0 1-a 1 0]

/-- Phase at a macroscopic point and time. -/
def phase (k x : V) (t : ℝ) := inner3 k x - freq k * t

variable {k : V} (m : Mode k)

/-- Continuum electric reading as a function of phase. -/
def electric (θ : ℝ) : V := scale (freq k) (tangent m θ)

/-- Continuum magnetic reading as a function of phase. -/
def magnetic (θ : ℝ) : V := cross3 k (tangent m θ)

/-- Negative time difference of the real carrier divided by the scaled tick. -/
def timeReading (θ e : ℝ) : V :=
  fun j => -(profile m (θ - phaseStep k e) j - profile m θ j) / (e * tick)

/-- Forward face difference of the real carrier divided by the spatial step. -/
def faceReading (θ e : ℝ) (a : Fin 3) : V :=
  fun j => (profile m (θ + e * k a) j - profile m θ j) / e

/-- Phase at a specified site and time layer. -/
def localPhase (k : V) (e : ℝ) (n : ℕ) (i : Stage1Native.SharedAction.CubicSite) :=
  latticePhase (scale e k) i - n * phaseStep k e

/-- Exactly the time difference of two consecutive native states. -/
theorem sample_time (e : ℝ) (n : ℕ) (i : Stage1Native.SharedAction.CubicSite) (j : Fin 3) :
    let q := history m e
    timeReading m (localPhase k e n i) e j =
      -(((q (n+1)).chi i j).re - ((q n).chi i j).re) / (e * tick) := by
  dsimp only [timeReading, history, carrier, localPhase]
  push_cast
  rw [show ((n:ℝ)+1) * phaseStep k e = n * phaseStep k e + phaseStep k e by ring,
    sub_add_eq_sub_sub]

/-- Exactly the face-neighbor difference of the same committed state. -/
theorem sample_face (e : ℝ) (n : ℕ) (i : Stage1Native.SharedAction.CubicSite) (a j : Fin 3) :
    let q := history m e n
    faceReading m (localPhase k e n i) e a j =
      (((q.chi (Stage2.CorkscrewMaxwell.shift i a 1) j).re - (q.chi i j).re) / e) := by
  have z : latticePhase (scale e k) (Stage2.CorkscrewMaxwell.shift i a 1) =
      latticePhase (scale e k) i + e*k a := by
    unfold latticePhase Stage2.CorkscrewMaxwell.shift
    simp [mul_add, Finset.sum_add_distrib, scale]
  dsimp only [faceReading, history, carrier, localPhase]
  rw [z, add_sub_right_comm]

theorem profile_deriv (θ : ℝ) (j : Fin 3) :
    HasDerivAt (fun t => profile m t j) (tangent m θ j) θ := by
  have h := (((Real.hasDerivAt_cos θ).const_mul (m.u j)).const_add (m.bias j)).fun_add
    ((Real.hasDerivAt_sin θ).const_mul (m.v j))
  simpa [profile, tangent] using h

theorem step_zero (k : V) : phaseStep k 0 = 0 := by simp [phaseStep]

theorem electric_limit (θ : ℝ) (j : Fin 3) :
    Tendsto (fun e => timeReading m θ e j) (𝓝[≠] 0) (𝓝 (electric m θ j)) := by
  have h := (phase_derivative k).const_sub θ
  have g : HasDerivAt (fun t => profile m t j) (tangent m θ j) (θ - phaseStep k 0) := by
    rw [step_zero, sub_zero]; exact profile_deriv m θ j
  have f := g.comp (h := fun e => θ - phaseStep k e) 0 h
  have l := (f.tendsto_slope_zero.neg).div_const tick
  rw [show -(tangent m θ j * -(tick * freq k)) / tick = electric m θ j by
    unfold electric scale tick ApprovedLight.step; ring] at l
  apply l.congr'
  filter_upwards with e
  simp only [Function.comp_apply, zero_add, step_zero, sub_zero, smul_eq_mul, timeReading]
  ring

theorem face_limit (θ : ℝ) (a j : Fin 3) :
    Tendsto (fun e => faceReading m θ e a j) (𝓝[≠] 0) (𝓝 (k a * tangent m θ j)) := by
  have g : HasDerivAt (fun t => profile m t j) (tangent m θ j) (θ + 0 * k a) := by
    simpa using profile_deriv m θ j
  have f := g.comp (h := fun e => θ + e * k a) 0
    (((hasDerivAt_id' (0:ℝ)).mul_const (k a)).const_add θ)
  have l := f.tendsto_slope_zero
  rw [one_mul, mul_comm (tangent m θ j)] at l
  apply l.congr'
  filter_upwards with e
  simp only [Function.comp_apply, zero_add, zero_mul, add_zero, smul_eq_mul, faceReading]
  ring

theorem magnetic_limit (θ : ℝ) (j : Fin 3) :
    Tendsto (fun e => spin (faceReading m θ e) j) (𝓝[≠] 0) (𝓝 (magnetic m θ j)) := by
  fin_cases j
  · exact (face_limit m θ 1 2).sub (face_limit m θ 2 1)
  · exact (face_limit m θ 2 0).sub (face_limit m θ 0 2)
  · exact (face_limit m θ 0 1).sub (face_limit m θ 1 0)

theorem transverse (θ : ℝ) : inner3 k (tangent m θ) = 0 := by
  have u := m.transverseU
  have v := m.transverseV
  unfold inner3 at *
  unfold tangent
  linear_combination -Real.sin θ * u + Real.cos θ * v

theorem perpendicular (x y : V) : inner3 x (cross3 x y) = 0 := by
  simp [inner3, cross3]; ring

theorem triple (x y z : V) (j : Fin 3) :
    cross3 x (cross3 y z) j = y j * inner3 x z - z j * inner3 x y := by
  fin_cases j <;> simp [inner3, cross3] <;> ring

theorem lagrange (x y : V) :
    inner3 (cross3 x y) (cross3 x y) = inner3 x x * inner3 y y - (inner3 x y)^2 := by
  simp [inner3, cross3]; ring

theorem inner_scale (r s : ℝ) (x y : V) :
    inner3 (scale r x) (scale s y) = r * s * inner3 x y := by
  unfold inner3 scale; ring

end
end LeanEinstein.Wave
