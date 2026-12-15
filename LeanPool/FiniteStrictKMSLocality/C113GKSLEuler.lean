/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PureResetChannel

/-! Actual completely positive Euler approximants to the general GKSL generator.
The quadratic error is derived. No exponential-limit or trace-norm conclusion
is assumed or asserted in this algebraic ingredient. -/

@[expose] public section

noncomputable section
open Matrix
open scoped C113 ComplexOrder MatrixOrder BigOperators Matrix.Norms.Elementwise Kronecker
namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- The continuous linear map given by multiplication by `A` and its adjoint. -/
def conjugationOperator (A : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => A * X * Aᴴ
    map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intros; simp }

/-- The completely positive noise term as a continuous linear map. -/
def noiseOperator (L : k → Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := noiseMap L
    map_add' := by
      intros
      simp [noiseMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intros
      simp [noiseMap, Finset.smul_sum] }

@[simp] theorem conjugationOperator_apply (A X : Matrix n n ℂ) :
    conjugationOperator A X = A * X * Aᴴ := rfl

@[simp] theorem noiseOperator_apply (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    noiseOperator L X = noiseMap L X := rfl

/-- The completely positive Euler step for the GKSL generator. -/
def gkslEuler (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) (h : ℝ) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  conjugationOperator (1 + (h : ℂ) • drift B (jumpIntensity L)) +
    (h : ℂ) • noiseOperator L

theorem gkslEuler_quadratic {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (h : ℝ) (X : Matrix n n ℂ) :
    gkslEuler B L h X = X + (h : ℂ) • generator B L X +
      ((h : ℂ)^2) • (drift B (jumpIntensity L) * X * (drift B (jumpIntensity L))ᴴ) := by
  simp only [gkslEuler, _root_.add_apply, _root_.smul_apply,
    conjugationOperator_apply, noiseOperator_apply, generator_drift hB,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
  module

theorem gkslEuler_operator_quadratic {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (h : ℝ) :
    gkslEuler B L h = 1 + (h : ℂ) • gkslOperator B L +
      ((h : ℂ)^2) • conjugationOperator (drift B (jumpIntensity L)) := by
  apply ContinuousLinearMap.ext
  intro X
  exact gkslEuler_quadratic hB L h X

theorem gkslEuler_amplification {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) (h : ℝ)
    (X : Matrix (n × m) (n × m) ℂ) :
    matrixAmplification (gkslEuler B L h) X =
      ((1 + (h : ℂ) • drift B (jumpIntensity L)) ⊗ₖ (1 : Matrix m m ℂ)) * X *
        ((1 + (h : ℂ) • drift B (jumpIntensity L)) ⊗ₖ (1 : Matrix m m ℂ))ᴴ +
      (h : ℂ) • matrixAmplification (noiseMap L) X := by
  rw [← matrixAmplification_conjugation]
  ext a b
  rfl

/-- The true Euler map is CP for every nonnegative step, in every finite ancilla.
It is generally not trace preserving; the O(h²) term must vanish in a genuine
norm convergence argument before a semigroup conclusion can be drawn. -/
theorem gkslEuler_amplification_posSemidef {m : Type*} [Finite m]
    (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) {h : ℝ} (hh : 0 ≤ h)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification (gkslEuler B L h) X).PosSemidef := by
  classical
  let := Fintype.ofFinite m
  rw [gkslEuler_amplification]
  have hc : 0 ≤ (h : ℂ) := by exact_mod_cast hh
  exact (hX.mul_mul_conjTranspose_same _).add
    ((noiseMap_amplification_posSemidef L hX).smul hc)

omit [Fintype n] [DecidableEq n] in
theorem matrixAmplification_operator_mul {m : Type*}
    (F G : Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    matrixAmplification (F * G) X =
      matrixAmplification F (matrixAmplification G X) := by
  ext a b
  rfl

theorem gkslEuler_pow_amplification_posSemidef {m : Type*} [Finite m]
    (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) {h : ℝ} (hh : 0 ≤ h)
    (r : ℕ) {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (matrixAmplification (gkslEuler B L h ^ r) X).PosSemidef := by
  induction r with
  | zero =>
    have hz : matrixAmplification
        (gkslEuler B L h ^ 0 : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) X = X := by
      ext a b
      rfl
    rw [hz]
    exact hX
  | succ r ih =>
    rw [pow_succ', matrixAmplification_operator_mul]
    exact gkslEuler_amplification_posSemidef B L hh ih

end C113
