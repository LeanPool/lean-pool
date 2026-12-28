/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardSquaredEquations
public import LeanPool.SchrodingerPoissonConvergence.RadialCartesian
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # The selected radial equations in the Cartesian standing normalization -/

@[expose] public section

namespace C19SchrodingerPoisson

open C19Core.CoarseGraining
open scoped ContDiff
noncomputable section

private theorem radial_dilated_trace (U : ℝ → ℝ) (d c : ℝ)
    (hU : ∀ z ≥ 0, ContDiffAt ℝ ∞ U z) (x : MacroPoint) :
    let s := d ^ 2 * radiusSq x
    continuumLap (radialCartesian (fun z => c * U (d ^ 2 * z))) x =
      c * d ^ 2 * (4 * s * deriv (deriv U) s + 6 * deriv U s) := by
  have hV : ∀ z ≥ 0, ContDiffAt ℝ ∞ (fun z => c * U (d ^ 2 * z)) z := by
    intro z hz
    have h : ContDiffAt ℝ ∞ (fun r : ℝ => U (d ^ 2 * r)) z :=
      (hU _ (mul_nonneg (sq_nonneg d) hz)).comp z (by fun_prop)
    exact contDiffAt_const.mul h
  have hD (z : ℝ) : deriv (fun r => c * U (d ^ 2 * r)) z = (c * d ^ 2) * deriv U (d ^ 2 * z) := by
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    simp only [smul_eq_mul]
    ring
  have hD₂ (z : ℝ) : deriv (deriv (fun r => c * U (d ^ 2 * r))) z =
      c * d ^ 2 * d ^ 2 * deriv (deriv U) (d ^ 2 * z) := by
    rw [funext hD, deriv_const_mul_field, deriv_comp_mul_left]
    simp only [smul_eq_mul]
    ring
  rw [radial_cartesian_laplacian _ hV, hD, hD₂]
  dsimp
  ring

/-- The chosen shot directly parameterizes both Schrödinger and Poisson
    profiles. The frequency uses the actual exterior limit normalization.
    This theorem concerns native coordinate scaling. -/
theorem choquard_cartesian_standing_equations (a M t₀ d L : ℝ) (hM : 1 ≤ M)
    (ha : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hGlobal : ∀ t : ℝ, choquardShotDecreasing a t₀ t) :
    let U := fun s => (choquardSquaredPath a t₀ s).1
    let W := fun s => (choquardSquaredPath a t₀ s).2
    let A := radialCartesian (fun s => (6 * Real.sqrt 2 / 19) * d ^ 2 * U (d ^ 2 * s))
    let V := radialCartesian (fun s => (6 / 19 : ℝ) * d ^ 2 * (W (d ^ 2 * s) - L))
    let freq := -(6 / 19 : ℝ) * d ^ 2 * (L - 1)
    ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ V ∧
    (∀ x, 12 * continuumLap A x - 38 * V x * A x + 38 * freq * A x = 0) ∧
    (∀ x, 12 * continuumLap V x - 19 * (A x) ^ 2 = 0) := by
  intro U W A V freq
  let uScale := (6 * Real.sqrt 2 / 19) * d ^ 2
  let vScale := (6 / 19 : ℝ) * d ^ 2
  have hSmooth (s : ℝ) (hs : 0 ≤ s) :
      ContDiffAt ℝ ∞ U s ∧ ContDiffAt ℝ ∞ W s :=
    choquard_squared_path_smooth_on_nonnegative a M t₀ hM ha h₀ hGlobal s hs
  have hU (s : ℝ) (hs : 0 ≤ s) := (hSmooth s hs).1
  have hW (s : ℝ) (hs : 0 ≤ s) : ContDiffAt ℝ ∞ (fun r => W r - L) s :=
    (hSmooth s hs).2.sub contDiffAt_const
  have hA (x : MacroPoint) :
      continuumLap A x = uScale * d ^ 2 * ((W (d ^ 2 * radiusSq x) - 1) * U (d ^ 2 * radiusSq x))
        := by
    have hEq := (choquard_squared_path_equations a M t₀ hM ha h₀ hGlobal
      (d ^ 2 * radiusSq x) (mul_nonneg (sq_nonneg _) (radius_sq_nonnegative x))).1
    change 4 * (d ^ 2 * radiusSq x) * deriv (deriv U) (d ^ 2 * radiusSq x) +
      6 * deriv U (d ^ 2 * radiusSq x) = _ at hEq
    change continuumLap (radialCartesian (fun s => uScale * U (d ^ 2 * s))) x = _
    rw [radial_dilated_trace _ d uScale hU, hEq]
  have hV (x : MacroPoint) : continuumLap V x = vScale * d ^ 2 * (U (d ^ 2 * radiusSq x)) ^ 2 := by
    have hEq := (choquard_squared_path_equations a M t₀ hM ha h₀ hGlobal
      (d ^ 2 * radiusSq x) (mul_nonneg (sq_nonneg _) (radius_sq_nonnegative x))).2
    change 4 * (d ^ 2 * radiusSq x) * deriv (deriv W) (d ^ 2 * radiusSq x) +
      6 * deriv W (d ^ 2 * radiusSq x) = _ at hEq
    change continuumLap (radialCartesian (fun z => vScale * ((fun r => W r - L) (d ^ 2 * z)))) x = _
    rw [radial_dilated_trace _ d vScale hW]
    have hEqD : deriv (fun s => W s - L) = deriv W :=
      funext fun s => deriv_sub_const L
    rw [hEqD, hEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply radial_cartesian_smooth
    intro z hz
    have h : ContDiffAt ℝ ∞ (fun r : ℝ => U (d ^ 2 * r)) z :=
      (hU _ (mul_nonneg (sq_nonneg d) hz)).comp z (by fun_prop)
    exact contDiffAt_const.mul h
  · apply radial_cartesian_smooth
    intro z hz
    have h : ContDiffAt ℝ ∞ (fun r : ℝ => W (d ^ 2 * r) - L) z :=
      (hW _ (mul_nonneg (sq_nonneg d) hz)).comp z (by fun_prop)
    exact contDiffAt_const.mul h
  · intro x
    rw [hA]
    dsimp only [A, V, freq, uScale, radialCartesian]
    ring
  · intro x
    rw [hV]
    dsimp only [A, uScale, vScale, radialCartesian]
    linear_combination ((-36 / 19 : ℝ) * d ^ 4 * (U (d ^ 2 * radiusSq x)) ^ 2) *
      (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

end
end C19SchrodingerPoisson
