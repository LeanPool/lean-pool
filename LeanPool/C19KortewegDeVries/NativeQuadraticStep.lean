/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.QuadraticForce

/-! # The quadratic force in the genuine centered V3.7 update -/

@[expose] public section

namespace C19KdV

open Complex Polynomial LeanDirac C19Core.CoarseGraining Filter
open scoped Topology
noncomputable section

variable {Site : Type}

/-- Scalar polynomials for the two surviving components after one centered step. -/
def stepPolynomials (g : C19Lattice Site) (h : ℝ) (u₀ v₀ du₀ dv₀ u v du dv : Site → ℂ)
    (i : Site) : ℂ[X] × ℂ[X] :=
  let F := forcePolynomials g u v du dv i
  (C 2 * affineField u du i - affineField u₀ du₀ i + C ((h : ℂ)^2) * F.1,
   C 2 * affineField v dv i - affineField v₀ dv₀ i + C ((h : ℂ)^2) * F.2)

/-- Full V3.7 advance of two affine data layers in the invariant two-axis sector. -/
theorem native_step_polynomials [Fintype Site] (g : C19Lattice Site) (h t : ℝ)
    (u₀ v₀ du₀ dv₀ u v du dv : Site → ℂ) :
    let P := stepPolynomials g h u₀ v₀ du₀ dv₀ u v du dv
    let a₀ := fun i => (affineField u₀ du₀ i).eval (t : ℂ)
    let b₀ := fun i => (affineField v₀ dv₀ i).eval (t : ℂ)
    let a := fun i => (affineField u du i).eval (t : ℂ)
    let b := fun i => (affineField v dv i).eval (t : ℂ)
    vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (polarizedLayer a₀ b₀ (fun _ => 0)))
      (stateOfLayer (polarizedLayer a b (fun _ => 0)))) =
        polarizedLayer (fun i => (P i).1.eval (t : ℂ))
          (fun i => (P i).2.eval (t : ℂ)) (fun _ => 0) := by
  dsimp only
  rw [polarized_centered_step]
  congr 1
  · funext i
    have hi := (Prod.mk.inj (force_polynomials_eval g u v du dv i t)).1
    simp only [stepPolynomials, eval_add, eval_sub, eval_mul, eval_C, scalarCenteredStep, hi]
  · funext i
    have hi := (Prod.mk.inj (force_polynomials_eval g u v du dv i t)).2
    simp only [stepPolynomials, eval_add, eval_sub, eval_mul, eval_C, scalarCenteredStep, hi]
  · funext i
    simp [scalarCenteredStep, polarizedChiForce, spectralRulerForce]

/-- The motionless data layer terms are affine, so the quadratic step coefficient
comes entirely from the native force. -/
theorem native_step_quadratic_coefficient (g : C19Lattice Site) (h : ℝ)
    (u₀ v₀ du₀ dv₀ u v du dv : Site → ℂ) (i : Site) :
    let P := stepPolynomials g h u₀ v₀ du₀ dv₀ u v du dv i
    let q := quadraticForce g u v du dv i
    (P.1.coeff 2, P.2.coeff 2) = ((h : ℂ)^2 * q.1, (h : ℂ)^2 * q.2) := by
  have ha (a da : Site → ℂ) : (affineField a da i).coeff 2 = 0 := by
    rw [affineField, mul_comm X]
    simp [coeff_mul_X]
  simp only [stepPolynomials, quadraticForce, coeff_add, coeff_sub, coeff_C_mul,
    ha, mul_zero, sub_zero, zero_add]

end

end C19KdV
