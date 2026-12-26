/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Core.Extensions.InfiniteDynamics
public import LeanPool.C19Core.C19Fourier

/-! # Transverse tangent of the exact V3.7 step -/

@[expose] public section

namespace Ehrenfest

noncomputable section

open LeanEinstein.V37Substrate LeanEinstein.Stage1.InfiniteDynamics
open Stage1Native.SharedAction
open scoped ComplexConjugate

/-- Scalar field at the sites of the infinite cubic lattice. -/
abbrev ScalarField := CubicSite → ℂ

/-- The two transverse directions are explicit components of the native matter field. -/
abbrev Transverse := Fin 2 → ScalarField

/-- The selected exact vacuum triplet. -/
def vacuumAxis : C3 := ![0, 0, (chi0 : ℂ)]

/-- The full native state along a transverse straight-line perturbation. -/
def vacuumLine (u : Transverse) (e : ℝ) : Field :=
  ⟨fun x => ![(e : ℂ) * u 0 x, (e : ℂ) * u 1 x, 0], fun _ => vacuumAxis⟩

/-- A complex component of the native C19 difference. -/
def difference19 (u : ScalarField) (x : CubicSite) : ℂ :=
  Stage1Native.scalarC19Laplacian infiniteGeometry u x

/-- The transverse operator obtained from the first variation of the native step. -/
def stiffness (u : ScalarField) (x : CubicSite) : ℂ :=
  (chi0 : ℂ) ^ 2 * u x + 2 * difference19 u x

private theorem difference19_mul (c : ℂ) (u : ScalarField) (x : CubicSite) :
    difference19 (fun y => c * u y) x = c * difference19 u x := by
  unfold difference19 Stage1Native.scalarC19Laplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem difference19_constant (c : ℂ) (x : CubicSite) :
    difference19 (fun _ => c) x = 0 := by
  simp [difference19, Stage1Native.scalarC19Laplacian]

theorem refold_lap (u : ScalarField) (x : CubicSite) :
    Stage1Native.scalarC19Laplacian infiniteGeometry u x = difference19 u x := rfl

private theorem scaled_area (u : ScalarField) (e : ℝ) (x : CubicSite) :
    difference19 (fun y => -(19 * ((e : ℂ) * u y))) x =
      -(19 * ((e : ℂ) * difference19 u x)) := by
  rw [show (fun y => -(19 * ((e : ℂ) * u y))) =
      (fun y => (-(e : ℂ) * 19) * u y) from funext fun y => by ring, difference19_mul]
  ring

/-- Both retained components of the matter gradient have the same linear
coefficient. The exact remainder is the onsite cubic. -/
theorem matter_gradient_expansion (u : Transverse) (e : ℝ) (x : CubicSite)
    (a : Fin 2) :
    gradP (vacuumLine u e) x a.castSucc =
      (e : ℂ) * stiffness (u a) x +
      (e : ℂ) ^ 3 * ((Complex.normSq (u 0 x) + Complex.normSq (u 1 x) : ℝ) : ℂ) * u a x := by
  fin_cases a
  · simp only [gradP, matterGradient, Stage1Native.c3Add, LeanDirac.c3Add,
      Stage1Native.c3ScaleReal, LeanDirac.c3ScaleReal, density, vacuumLine, Fin.isValue,
      vacuumAxis, chi0, Complex.ofReal_ofNat, Fin.sum_univ_succ, Matrix.cons_val_zero, map_zero,
      Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
      Complex.normSq_ofNat, Finset.sum_const, Finset.card_singleton, one_smul, zero_add, map_mul,
      Complex.normSq_ofReal, add_zero, Complex.ofReal_add,
      Complex.ofReal_mul, Fin.zero_eta, Fin.castSucc_zero, Complex.ofReal_div, adj,
      Matrix.cons_val_one, neg_zero, areaLap, lap, W, wedge, zero_mul, sub_self, refold_lap,
      Matrix.cons_val, mul_zero, zero_sub, mul_neg, stiffness, ← Complex.ofReal_pow]
    rw [scaled_area (u 0) e x]
    simp only [map_ofNat]
    push_cast
    norm_num
    ring
  · simp only [gradP, matterGradient, Stage1Native.c3Add, LeanDirac.c3Add,
      Stage1Native.c3ScaleReal, LeanDirac.c3ScaleReal, density, vacuumLine, Fin.isValue,
      vacuumAxis, chi0, Complex.ofReal_ofNat, Fin.sum_univ_succ, Matrix.cons_val_zero, map_zero,
      Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
      Complex.normSq_ofNat, Finset.sum_const, Finset.card_singleton, one_smul, zero_add, map_mul,
      Complex.normSq_ofReal, add_zero, Complex.ofReal_add,
      Complex.ofReal_mul, Fin.mk_one, Fin.castSucc_one, Matrix.cons_val_one, Complex.ofReal_div,
      adj, areaLap, lap, W, wedge, zero_mul, sub_self, refold_lap, Matrix.cons_val,
      mul_zero, zero_sub, mul_neg, stiffness, ← Complex.ofReal_pow]
    rw [scaled_area (u 1) e x]
    simp only [map_ofNat]
    push_cast
    norm_num
    ring

/-- The regulator gradient is exactly quadratic on this transverse line. Its
full centered step therefore has zero first derivative along the line. -/
theorem regulator_gradient_homogeneous (u : Transverse) (e : ℝ) (x : CubicSite)
    (j : Fin 3) :
    gradC (vacuumLine u e) x j = (e : ℂ) ^ 2 * gradC (vacuumLine u 1) x j := by
  have h1 (v : ScalarField) :
      difference19 (fun y => -(19 * v y)) x = -(19 * difference19 v x) := by
    simpa using scaled_area v 1 x
  fin_cases j
  · simp [gradC, regulatorGradient, Stage1Native.c3Add, LeanDirac.c3Add,
      Stage1Native.c3ScaleReal, LeanDirac.c3ScaleReal, areaLap, lap, W, adj, wedge, vacuumLine,
      vacuumAxis, density, Fin.sum_univ_succ, map_mul, refold_lap, difference19_constant,
      chi0, Complex.normSq_ofReal, ← Complex.ofReal_pow]
  · simp [gradC, regulatorGradient, Stage1Native.c3Add, LeanDirac.c3Add,
      Stage1Native.c3ScaleReal, LeanDirac.c3ScaleReal, areaLap, lap, W, adj, wedge, vacuumLine,
      vacuumAxis, density, Fin.sum_univ_succ, map_mul, refold_lap, difference19_constant,
      chi0, Complex.normSq_ofReal, ← Complex.ofReal_pow]
  · simp only [gradC, regulatorGradient, Stage1Native.c3Add, LeanDirac.c3Add,
      Stage1Native.c3ScaleReal, LeanDirac.c3ScaleReal, density, vacuumLine, Fin.isValue,
      vacuumAxis, chi0, Complex.ofReal_ofNat, Fin.sum_univ_succ, Matrix.cons_val_zero, map_mul,
      Complex.normSq_ofReal, Matrix.cons_val_succ, Finset.univ_unique, Fin.default_eq_zero,
      Matrix.cons_val_fin_one, map_zero, Finset.sum_const_zero, add_zero, Complex.normSq_ofNat,
      Finset.sum_const, Finset.card_singleton, one_smul, zero_add, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_div, Fin.reduceFinMk, Matrix.cons_val, Complex.ofReal_neg,
      adj, Complex.conj_ofReal, areaLap, lap, W, wedge, mul_zero, zero_sub, refold_lap,
      Matrix.cons_val_one, difference19_constant, ← Complex.ofReal_pow, Complex.ofReal_one, one_mul]
    rw [scaled_area (u 0) e x, scaled_area (u 1) e x, h1 (u 0), h1 (u 1)]
    push_cast
    norm_num
    ring

/-- One action-derived scalar tangent time step. -/
def transverseStep (dt : ℝ) (old now : ScalarField) (x : CubicSite) : ℂ :=
  2 * now x - old x - (dt : ℂ) ^ 2 * stiffness now x

theorem origin_polynomial_derivative (a b : ℂ) :
    HasDerivAt (fun e : ℝ => (e : ℂ) * a + (e : ℂ) ^ 3 * b) a 0 := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const a
  have h3 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow 3).mul_const b
  simpa using h.fun_add h3

/-- A compiled differentiation of the simultaneous action step, at both
transverse components. -/
theorem action_transverse_step (dt : ℝ) (old now : Transverse) (x : CubicSite)
    (a : Fin 2) :
    HasDerivAt (fun e => (next dt (vacuumLine old e) (vacuumLine now e)).psi x a.castSucc)
      (transverseStep dt (old a) (now a) x) 0 := by
  have hb (u : Transverse) (e : ℝ) :
      (vacuumLine u e).psi x a.castSucc = (e : ℂ) * u a x := by
    fin_cases a <;> rfl
  rw [show (fun e => (next dt (vacuumLine old e) (vacuumLine now e)).psi x a.castSucc) =
    (fun e : ℝ =>
    (e : ℂ) * transverseStep dt (old a) (now a) x +
      (e : ℂ) ^ 3 * (-(dt : ℂ) ^ 2 *
        ((Complex.normSq (now 0 x) + Complex.normSq (now 1 x) : ℝ) : ℂ) * now a x)) from
      funext fun e => by
        simp only [next, advance, hb, matter_gradient_expansion, transverseStep]
        ring]
  exact origin_polynomial_derivative _ _

/-- The centered update of the regulator has zero first derivative for the
same native perturbation sequence used in the matter theorem. -/
theorem action_regulator_step (dt : ℝ) (old now : Transverse) (x : CubicSite)
    (j : Fin 3) :
    HasDerivAt (fun e => (next dt (vacuumLine old e) (vacuumLine now e)).chi x j)
      0 0 := by
  have h2 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow 2).const_mul
    (-(dt : ℂ)^2 * gradC (vacuumLine now 1) x j)
  have hh := h2.const_add (vacuumAxis j)
  have he (e : ℝ) :
      (next dt (vacuumLine old e) (vacuumLine now e)).chi x j =
       vacuumAxis j + (-(dt : ℂ)^2 * gradC (vacuumLine now 1) x j) * (e : ℂ)^2 := by
    change 2 * vacuumAxis j - vacuumAxis j - (dt : ℂ)^2 * gradC (vacuumLine now e) x j = _
    rw [regulator_gradient_homogeneous]
    ring
  simp only [he]
  simpa using hh

end

end Ehrenfest
