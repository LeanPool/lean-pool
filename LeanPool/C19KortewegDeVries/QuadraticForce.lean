/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.AmplitudeTangent
public import Mathlib.Algebra.Polynomial.Div

/-! # Exact nonlinear forcing in a localized live perturbation -/

@[expose] public section

namespace C19KdV

open C19Core.CoarseGraining LeanDirac Polynomial Complex
noncomputable section

variable {Site : Type}

/-- The path and its conjugate are polynomials in one real launch amplitude. -/
def affineField (u du : Site → ℂ) : Site → ℂ[X] :=
  fun i => C (u i) + X * C (du i)

/-- Conjugation of the path at real launch amplitudes. -/
def affineConjugate (u du : Site → ℂ) : Site → ℂ[X] :=
  fun i => affineField (fun j => star (u j)) (fun j => star (du j)) i

theorem affine_eval (u du : Site → ℂ) (i : Site) (t : ℝ) :
    (affineField u du i).eval (t : ℂ) = u i + t * du i := by
  simp only [affineField, eval_add, eval_mul, eval_C, eval_X]

theorem conjugate_eval (u du : Site → ℂ) (i : Site) (t : ℝ) :
    (affineConjugate u du i).eval (t : ℂ) = star ((affineField u du i).eval (t : ℂ)) := by
  simp [affineConjugate, affine_eval, mul_comm]

/-- The same directed C19 difference applied coefficient by coefficient. -/
def polynomialStencil (g : C19Lattice Site) (u : Site → ℂ[X]) (i : Site) : ℂ[X] :=
  ∑ n, C (↑(2 * c19Weight n) : ℂ) * (u (g.neighbor i n) - u i)

theorem stencil_eval (g : C19Lattice Site) (u : Site → ℂ[X]) (i : Site) (t : ℂ) :
    (polynomialStencil g u i).eval (t : ℂ) =
      spectralRulerForce g (fun j => (u j).eval (t : ℂ)) i := by
  unfold polynomialStencil spectralRulerForce
  change (evalRingHom t) (∑ n, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [Complex.real_smul]

/-- The native flat restoring well as a polynomial in the perturbed density. -/
def polynomialWell (s : ℂ[X]) : ℂ[X] := C (3 / 19^8) * (s - C (19^2))^5

private theorem well_eval {s : ℂ[X]} {t : ℂ} {b : ℝ} (h : s.eval (t : ℂ) = b) :
    (polynomialWell s).eval (t : ℂ) = (calibrationWell b : ℂ) := by
  simp [polynomialWell, calibrationWell, h]
  ring

/-- First and second fields are restricted only to their invariant axes.
The launch perturbations and background can vary independently at every site. -/
def forcePolynomials (g : C19Lattice Site) (u v du dv : Site → ℂ) (i : Site) :
    ℂ[X] × ℂ[X] :=
  let a := affineField u du
  let b := affineField v dv
  let ac := affineConjugate u du i
  let bc := affineConjugate v dv i
  let p := a i * ac
  let s := b i * bc
  let area := polynomialStencil g (fun j => b j * a j) i
  (-(p + s) * a i + bc * area * C (1/361),
   -(p + polynomialWell s) * b i + polynomialStencil g b i + ac * area * C (1/361))

/-- This is an exact representation of both native forces at every real launch amplitude. -/
theorem force_polynomials_eval (g : C19Lattice Site) (u v du dv : Site → ℂ)
    (i : Site) (t : ℝ) :
    let a := fun j => (affineField u du j).eval (t : ℂ)
    let b := fun j => (affineField v dv j).eval (t : ℂ)
    ((forcePolynomials g u v du dv i).1.eval (t : ℂ),
      (forcePolynomials g u v du dv i).2.eval (t : ℂ)) =
      (polarizedPsiForce g a b (fun _ => 0) i, polarizedChiForce g a b (fun _ => 0) i) := by
  dsimp only
  have hs : (affineField v dv i * affineConjugate v dv i).eval (t : ℂ) =
      (normSq ((affineField v dv i).eval (t : ℂ)) : ℂ) := by
    rw [eval_mul, conjugate_eval]; exact Complex.mul_conj _
  have hzero : spectralRulerForce g (fun _ => (0 : ℂ)) i = 0 := by
    simp [spectralRulerForce]
  simp only [forcePolynomials, polarizedPsiForce, polarizedChiForce, well_eval hs, eval_add,
    eval_mul, eval_neg, eval_C, conjugate_eval, stencil_eval, map_zero, add_zero,
    Complex.ofReal_add, star_zero, zero_mul, Prod.mk.injEq, Pi.mul_def]
  rw [← Complex.mul_conj ((affineField u du i).eval (t : ℂ)),
    ← Complex.mul_conj ((affineField v dv i).eval (t : ℂ))]
  simp only [starRingEnd_apply]
  constructor <;> ring

/-- The order-two coefficient pair prior to projecting onto a single acoustic branch. -/
def quadraticForce (g : C19Lattice Site) (u v du dv : Site → ℂ) (i : Site) : ℂ × ℂ :=
  ((forcePolynomials g u v du dv i).1.coeff 2, (forcePolynomials g u v du dv i).2.coeff 2)

private theorem polynomial_decompose (P : ℂ[X]) :
    ∀ t : ℂ, P.eval (t : ℂ) = P.coeff 0 + t * P.coeff 1 + t^2 * P.coeff 2 +
      t^3 * (P.divX.divX.divX).eval (t : ℂ) := by
  intro t
  have he (Q : ℂ[X]) :
      Q.eval (t : ℂ) = t * Q.divX.eval (t : ℂ) + Q.coeff 0 := by
    have hf := congrArg (fun R : ℂ[X] => R.eval (t : ℂ)) (divX_mul_X_add Q)
    simpa only [eval_add, eval_mul, eval_X, eval_C, mul_comm] using hf.symm
  have h₀ := he P
  have h₁ := he P.divX
  have h₂ := he P.divX.divX
  rw [h₁, h₂] at h₀
  simpa [coeff_divX, pow_succ, add_comm, add_left_comm, add_assoc, mul_add, mul_assoc] using h₀

/-- Exact finite-amplitude force split, retaining the full higher-order remainder. -/
theorem native_force_quadratic_split (g : C19Lattice Site) (u v du dv : Site → ℂ)
    (i : Site) (t : ℝ) :
    let a := fun j => (affineField u du j).eval (t : ℂ)
    let b := fun j => (affineField v dv j).eval (t : ℂ)
    let Q := forcePolynomials g u v du dv i
    let q := quadraticForce g u v du dv i
    polarizedPsiForce g a b (fun _ => 0) i =
      Q.1.coeff 0 + t * Q.1.coeff 1 + (t : ℂ)^2 * q.1 +
        (t : ℂ)^3 * (Q.1.divX.divX.divX).eval (t : ℂ) ∧
    polarizedChiForce g a b (fun _ => 0) i =
      Q.2.coeff 0 + t * Q.2.coeff 1 + (t : ℂ)^2 * q.2 +
        (t : ℂ)^3 * (Q.2.divX.divX.divX).eval (t : ℂ) := by
  have he := Prod.mk.inj (force_polynomials_eval g u v du dv i t)
  exact ⟨he.1.symm.trans (polynomial_decompose _ t),
    he.2.symm.trans (polynomial_decompose _ t)⟩

end

end C19KdV
