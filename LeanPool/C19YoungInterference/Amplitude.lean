/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Experiment

/-! # Exact amplitude scaling of a transverse launch -/

@[expose] public section

namespace YoungInterference
namespace Amplitude

noncomputable section
open Native Stage1Native
open scoped BigOperators

/-- A real scalar readout at each site of the periodic cube. -/
abbrev Scalar (N : ℕ) := Torus N → ℝ

/-- Lift one scalar field into the transverse component of the real layer. -/
def transverse {N : ℕ} (u : Scalar N) : Layer N :=
  fun x j => if j = 1 then u x else 0

/-- Weighted native C19 spring difference of a scalar field. -/
def scalarLap {N : ℕ} (u : Scalar N) (x : Torus N) : ℝ :=
  ∑ d : C19Neighbor, c19Weight d * (u x - u (shift x d))

/-- Centered recurrence for the transverse first variation. -/
def springStep {N : ℕ} (h : ℝ) (u v : Scalar N) : Scalar N :=
  fun x => 2 * v x - u x - h ^ 2 * (2 * scalarLap v x)

/-- In coordinates (radial remainder, linear transverse value, transverse
remainder), the actual χ components are 19 + a^10*r and a*(u+a^10*e). -/
structure Coordinates (N : ℕ) where
  /-- Radial coefficient multiplying the tenth power of launch amplitude. -/
  radial : Scalar N
  /-- Linear transverse wave multiplying the launch amplitude. -/
  wave : Scalar N
  /-- Transverse remainder multiplying the eleventh power of launch amplitude. -/
  error : Scalar N

/-- Reassemble an exact radial and transverse layer from the scaled coordinates. -/
def profile {N : ℕ} (a : ℝ) (z : Coordinates N) : Layer N := fun x j =>
  if j = 0 then 19 + a ^ 10 * z.radial x
  else if j = 1 then a * (z.wave x + a ^ 10 * z.error x)
  else 0

/-- Restoring-well coefficient after factoring out the tenth power of launch amplitude. -/
def coefficient {N : ℕ} (a : ℝ) (z : Coordinates N) (x : Torus N) : ℝ :=
  3 * (38 * a ^ 8 * z.radial x + a ^ 18 * (z.radial x) ^ 2 +
    (z.wave x + a ^ 10 * z.error x) ^ 2) ^ 5 / 19 ^ 8

theorem well_profile {N : ℕ} (a : ℝ) (z : Coordinates N) (x : Torus N) :
    well (profile a z x) = a ^ 10 * coefficient a z x := by
  have hd : radiusSq (profile a z x) - 19 ^ 2 =
      a ^ 2 * (38 * a ^ 8 * z.radial x + a ^ 18 * (z.radial x) ^ 2 +
        (z.wave x + a ^ 10 * z.error x) ^ 2) := by
    simp [radiusSq, profile, Fin.sum_univ_succ]
    ring
  rw [well, hd, mul_pow]
  unfold coefficient
  ring

/-- One native centered step in the scaled radial and transverse variables. -/
def nextCoordinates {N : ℕ} (h a : ℝ) (u v : Coordinates N) : Coordinates N where
  radial x := springStep h u.radial v.radial x -
    h ^ 2 * coefficient a v x * (19 + a ^ 10 * v.radial x)
  wave := springStep h u.wave v.wave
  error x := springStep h u.error v.error x -
    h ^ 2 * coefficient a v x * (v.wave x + a ^ 10 * v.error x)

private theorem profile_lap_radial {N : ℕ} (a : ℝ) (z : Coordinates N) (x : Torus N) :
    laplace (profile a z) x 0 = a ^ 10 * scalarLap z.radial x := by
  unfold laplace scalarLap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp [profile]
  ring

private theorem profile_lap_transverse {N : ℕ} (a : ℝ) (z : Coordinates N) (x : Torus N) :
    laplace (profile a z) x 1 =
      a * (scalarLap z.wave x + a ^ 10 * scalarLap z.error x) := by
  unfold laplace scalarLap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp [profile]
  ring

/-- The three rescaled coordinates are an exact algebraic description of
the original nonlinear step, including at a = 0. -/
theorem profile_next {N : ℕ} (h a : ℝ) (u v : Coordinates N) :
    layerStep h (profile a u) (profile a v) = profile a (nextCoordinates h a u v) := by
  funext x j
  fin_cases j
  · change layerStep h (profile a u) (profile a v) x 0 =
        profile a (nextCoordinates h a u v) x 0
    simp only [layerStep, well_profile, profile_lap_radial]
    simp [profile, nextCoordinates, springStep]
    ring
  · change layerStep h (profile a u) (profile a v) x 1 =
        profile a (nextCoordinates h a u v) x 1
    simp only [layerStep, well_profile, profile_lap_transverse]
    simp [profile, nextCoordinates, springStep]
    ring
  · simp [layerStep, profile, laplace]

/-- Prepare a transverse wave with zero radial and transverse-remainder coordinates. -/
def initial {N : ℕ} (u : Scalar N) : Coordinates N := ⟨0, u, 0⟩

/-- Iterate the exact amplitude-scaled recurrence from two prepared layers. -/
def history {N : ℕ} (h a : ℝ) (u v : Scalar N) : ℕ → Coordinates N
  | 0 => initial u
  | 1 => initial v
  | n + 2 => nextCoordinates h a (history h a u v n) (history h a u v (n + 1))

theorem profile_history {N : ℕ} (h a : ℝ) (u v : Scalar N) (n : ℕ) :
    launched h (transverse u) (transverse v) a n = profile a (history h a u v n) := by
  have start (f : Scalar N) : prepare a (transverse f) = profile a (initial f) := by
    funext x j
    fin_cases j <;> simp [prepare, reference, transverse, profile, initial]
  induction n using Nat.twoStepInduction with
  | zero => exact start u
  | one => exact start v
  | more n h₀ h₁ =>
    change layerStep h (launched h (transverse u) (transverse v) a n)
      (launched h (transverse u) (transverse v) a (n + 1)) = _
    rw [history, h₀, h₁, profile_next]

theorem tangent_wave {N : ℕ} (h a : ℝ) (u v : Scalar N) (n : ℕ) (x : Torus N) :
    tangent h (transverse u) (transverse v) n x 1 = (history h a u v n).wave x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [tangent, transverse, history, initial]
  | one => simp [tangent, transverse, history, initial]
  | more n h₀ h₁ =>
    simp [tangent, history, linearStep, laplace, nextCoordinates, springStep, scalarLap, h₀, h₁]

theorem transverse_exact {N : ℕ} (h a : ℝ) (u v : Scalar N) (n : ℕ) (x : Torus N) :
    launched h (transverse u) (transverse v) a n x 1 =
      a * tangent h (transverse u) (transverse v) n x 1 +
        a ^ 11 * (history h a u v n).error x := by
  rw [profile_history, tangent_wave h a]
  simp [profile]
  ring

theorem coordinate_continuity {N : ℕ} (h : ℝ) (u v : Scalar N) (n : ℕ) (x : Torus N) :
    Continuous (fun a => (history h a u v n).radial x) ∧
    Continuous (fun a => (history h a u v n).wave x) ∧
    Continuous (fun a => (history h a u v n).error x) := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [history, initial, continuous_const]
  | one => simp [history, initial, continuous_const]
  | more n h₀ h₁ =>
    have oldR (y : Torus N) := (h₀ y).1
    have oldW (y : Torus N) := (h₀ y).2.1
    have oldE (y : Torus N) := (h₀ y).2.2
    have nowR (y : Torus N) := (h₁ y).1
    have nowW (y : Torus N) := (h₁ y).2.1
    have nowE (y : Torus N) := (h₁ y).2.2
    simp only [history, nextCoordinates, coefficient, springStep, scalarLap]
    exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

end
end Amplitude
end YoungInterference
