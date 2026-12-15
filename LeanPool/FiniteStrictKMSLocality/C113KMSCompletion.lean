/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ModularLift

/-! C113KMSCompletion for the selected C113 scope. -/

@[expose] public section


open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Positive diagonal modular matrix in its eigenbasis. -/
def modularDiagonal (m : n → ℝ) : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (m i : ℂ))

/-- DRE13 finite diagonal-basis completion, with no exponential/spectral bridge assumed. -/
noncomputable def thermalCompletion (m : n → ℝ) (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j ↦ (Complex.I / 2) * (((m j : ℂ) - m i) / ((m i : ℂ) + m j)) * Q i j

omit [Fintype n] in
lemma modularDiagonal_hermitian (m : n → ℝ) : (modularDiagonal m).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [modularDiagonal, Matrix.conjTranspose_apply]
  · simp [modularDiagonal, Matrix.conjTranspose_apply, h, Ne.symm h]

omit [Fintype n] in
lemma modularDiagonal_posDef (m : n → ℝ) (hm : ∀ i, 0 < m i) :
    (modularDiagonal m).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  exact_mod_cast hm i

omit [DecidableEq n] in
lemma thermalCompletion_trace (m : n → ℝ) (Q : Matrix n n ℂ) :
    Matrix.trace (thermalCompletion m Q) = 0 := by
  simp [Matrix.trace, thermalCompletion]

omit [Fintype n] [DecidableEq n] in
lemma thermalCompletion_add (m : n → ℝ) (A B : Matrix n n ℂ) :
    thermalCompletion m (A + B) = thermalCompletion m A + thermalCompletion m B := by
  ext i j
  simp only [thermalCompletion, Matrix.add_apply]
  ring

omit [Fintype n] [DecidableEq n] in
lemma thermalCompletion_sub (m : n → ℝ) (A B : Matrix n n ℂ) :
    thermalCompletion m (A - B) = thermalCompletion m A - thermalCompletion m B := by
  ext i j
  simp only [thermalCompletion, Matrix.sub_apply]
  ring

omit [Fintype n] [DecidableEq n] in
lemma thermalCompletion_smul (m : n → ℝ) (a : ℂ) (A : Matrix n n ℂ) :
    thermalCompletion m (a • A) = a • thermalCompletion m A := by
  ext i j
  simp only [thermalCompletion, Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype n] in
lemma thermalCompletion_one (m : n → ℝ) : thermalCompletion m (1 : Matrix n n ℂ) = 0 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [thermalCompletion]
  · simp [thermalCompletion, h]

omit [Fintype n] [DecidableEq n] in
lemma thermalCompletion_hermitian (m : n → ℝ) {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) : (thermalCompletion m Q).IsHermitian := by
  ext i j
  have h := congrFun (congrFun hQ i) j
  simp only [Matrix.conjTranspose_apply] at h ⊢
  simp only [thermalCompletion, star_mul, star_div₀, star_sub, star_add,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  change star (Q j i) * _ = _
  rw [h]
  rw [add_comm (m j : ℂ) (m i : ℂ)]
  ring

lemma thermalCompletion_sylvester (m : n → ℝ) (hm : ∀ i, 0 < m i)
    (Q : Matrix n n ℂ) :
    thermalCompletion m Q * modularDiagonal m + modularDiagonal m * thermalCompletion m Q =
      (Complex.I / 2) • (Q * modularDiagonal m - modularDiagonal m * Q) := by
  ext i j
  have hn : ((m i : ℂ) + m j) ≠ 0 := by
    norm_cast
    linarith [hm i, hm j]
  simp only [modularDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, thermalCompletion]
  field_simp
  ring

section Generator
variable {k : Type*} [Fintype k]

/-- Total jump intensity obtained by summing the jump Gram matrices. -/
noncomputable def jumpIntensity (L : k → Matrix n n ℂ) : Matrix n n ℂ := ∑ a, (L a)ᴴ * L a

/-- Schrödinger-picture noise map obtained by summing the jump conjugations. -/
noncomputable def noiseMap (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a, L a * X * (L a)ᴴ

/-- Heisenberg adjoint of the noise map. -/
noncomputable def noiseAdjoint (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a, (L a)ᴴ * X * L a

/-- The strict-KMS metric action, multiplying on both sides by the modular matrix. -/
noncomputable def gamma (M X : Matrix n n ℂ) : Matrix n n ℂ := M * X * M

/-- Actual state-acting finite GKSL expression (no semigroup assertion). -/
noncomputable def generator (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  -Complex.I • (B * X - X * B) + noiseMap L X -
    (1 / 2 : ℂ) • (jumpIntensity L * X + X * jumpIntensity L)

/-- Actual trace-Hilbert-Schmidt adjoint expression, under Hermitian B. -/
noncomputable def generatorAdjoint (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • (B * X - X * B) + noiseAdjoint L X -
    (1 / 2 : ℂ) • (jumpIntensity L * X + X * jumpIntensity L)

omit [DecidableEq n] in
lemma jumpIntensity_hermitian (L : k → Matrix n n ℂ) : (jumpIntensity L).IsHermitian := by
  simp [jumpIntensity, Matrix.IsHermitian, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul]

lemma generatorAdjoint_one (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) :
    generatorAdjoint B L 1 = 0 := by
  simp only [generatorAdjoint, noiseAdjoint, mul_one, one_mul, sub_self,
    smul_zero, zero_add, jumpIntensity]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.zero_apply]
  ring

omit [DecidableEq n] in
lemma noise_kms {M : Matrix n n ℂ} (_hM : M.IsHermitian)
    (L : k → Matrix n n ℂ) (hL : ∀ a, M * (L a)ᴴ = L a * M)
    (X : Matrix n n ℂ) : noiseMap L (gamma M X) = gamma M (noiseAdjoint L X) := by
  simp only [noiseMap, noiseAdjoint, gamma, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  calc
    L a * (M * X * M) * (L a)ᴴ = (L a * M) * X * (M * (L a)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = (M * (L a)ᴴ) * X * (L a * M) := by rw [← hL a, hL a]
    _ = M * ((L a)ᴴ * X * L a) * M := by simp only [Matrix.mul_assoc]

/-- The Hamiltonian and anticommutator terms combined into a single drift matrix. -/
noncomputable def drift (B Q : Matrix n n ℂ) : Matrix n n ℂ :=
  -Complex.I • B - (1 / 2 : ℂ) • Q

omit [Fintype n] [DecidableEq n] in
lemma drift_star {B Q : Matrix n n ℂ} (hB : B.IsHermitian) (hQ : Q.IsHermitian) :
    (drift B Q)ᴴ = Complex.I • B - (1 / 2 : ℂ) • Q := by
  simp [drift, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hB.eq, hQ.eq]

omit [DecidableEq n] in
lemma generator_drift {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    generator B L X = drift B (jumpIntensity L) * X +
      X * (drift B (jumpIntensity L))ᴴ + noiseMap L X := by
  rw [drift_star hB (jumpIntensity_hermitian L)]
  simp only [generator, drift, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub]
  module

omit [DecidableEq n] in
lemma generatorAdjoint_drift {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    generatorAdjoint B L X = (drift B (jumpIntensity L))ᴴ * X +
      X * drift B (jumpIntensity L) + noiseAdjoint L X := by
  rw [drift_star hB (jumpIntensity_hermitian L)]
  simp only [generatorAdjoint, drift, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub]
  module

omit [DecidableEq n] in
lemma drift_modular {M B Q : Matrix n n ℂ}
    (hB : B.IsHermitian) (hQ : Q.IsHermitian)
    (hSyl : B * M + M * B = (Complex.I / 2) • (Q * M - M * Q)) :
    drift B Q * M = M * (drift B Q)ᴴ := by
  rw [drift_star hB hQ]
  have h := congrArg (fun A : Matrix n n ℂ ↦ -Complex.I • A) hSyl
  simp only [smul_add, smul_sub, smul_smul] at h
  have hc : -Complex.I * (Complex.I / 2) = (1 / 2 : ℂ) := by
    simp [div_eq_mul_inv, ← mul_assoc]
  rw [hc] at h
  simp only [drift, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  apply sub_eq_zero.mp
  calc
    (-Complex.I • (B * M) - (1 / 2 : ℂ) • (Q * M)) -
        (Complex.I • (M * B) - (1 / 2 : ℂ) • (M * Q)) =
      (-Complex.I • (B * M) + -Complex.I • (M * B)) -
        ((1 / 2 : ℂ) • (Q * M) - (1 / 2 : ℂ) • (M * Q)) := by module
    _ = 0 := sub_eq_zero.mpr h

omit [DecidableEq n] in
lemma generator_kms {M B : Matrix n n ℂ} (hM : M.IsHermitian) (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (hL : ∀ a, M * (L a)ᴴ = L a * M)
    (hSyl : B * M + M * B =
      (Complex.I / 2) • (jumpIntensity L * M - M * jumpIntensity L))
    (X : Matrix n n ℂ) : generator B L (gamma M X) = gamma M (generatorAdjoint B L X) := by
  have hA := drift_modular hB (jumpIntensity_hermitian L) hSyl
  rw [generator_drift hB, generatorAdjoint_drift hB]
  rw [noise_kms hM L hL]
  simp only [gamma, mul_add, add_mul]
  congr 2
  · calc
      drift B (jumpIntensity L) * (M * X * M) =
        (drift B (jumpIntensity L) * M) * X * M := by simp only [Matrix.mul_assoc]
      _ = (M * (drift B (jumpIntensity L))ᴴ) * X * M := by rw [hA]
      _ = M * ((drift B (jumpIntensity L))ᴴ * X) * M := by simp only [Matrix.mul_assoc]
  · calc
      (M * X * M) * (drift B (jumpIntensity L))ᴴ =
        M * X * (M * (drift B (jumpIntensity L))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = M * X * (drift B (jumpIntensity L) * M) := by rw [← hA]
      _ = M * (X * drift B (jumpIntensity L)) * M := by simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
lemma noise_hilbertSchmidt (L : k → Matrix n n ℂ) (X Y : Matrix n n ℂ) :
    Matrix.trace (Yᴴ * noiseMap L X) = Matrix.trace ((noiseAdjoint L Y)ᴴ * X) := by
  simp only [noiseMap, noiseAdjoint, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (Yᴴ * L a) X (L a)ᴴ

omit [DecidableEq n] in
/-- This proves the displayed adjoint is the actual trace-Hilbert-Schmidt adjoint. -/
lemma generator_hilbertSchmidt {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (X Y : Matrix n n ℂ) :
    Matrix.trace (Yᴴ * generator B L X) = Matrix.trace ((generatorAdjoint B L Y)ᴴ * X) := by
  rw [generator_drift hB, generatorAdjoint_drift hB]
  simp only [mul_add, add_mul, Matrix.trace_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [noise_hilbertSchmidt]
  congr 2
  · simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]

omit [DecidableEq n] in
lemma generator_trace_preserving {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix.trace (generator B L X) = 0 := by
  classical
  have h := generator_hilbertSchmidt hB L X 1
  simpa only [Matrix.conjTranspose_one, one_mul, generatorAdjoint_one,
    Matrix.conjTranspose_zero, zero_mul, Matrix.trace_zero] using h

omit [DecidableEq n] in
lemma generator_stationary {M B : Matrix n n ℂ} (hM : M.IsHermitian) (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ) (hL : ∀ a, M * (L a)ᴴ = L a * M)
    (hSyl : B * M + M * B =
      (Complex.I / 2) • (jumpIntensity L * M - M * jumpIntensity L)) :
    generator B L (M * M) = 0 := by
  classical
  have h := generator_kms hM hB L hL hSyl 1
  simpa only [gamma, mul_one, generatorAdjoint_one, mul_zero, zero_mul] using h

/-- Completion, KMS symmetry, trace preservation and stationarity for finite modular jumps. -/
theorem diagonal_kms_completion (m : n → ℝ) (hm : ∀ i, 0 < m i)
    (L : k → Matrix n n ℂ)
    (hL : ∀ a, modularDiagonal m * (L a)ᴴ = L a * modularDiagonal m) :
    let B := thermalCompletion m (jumpIntensity L)
    B.IsHermitian ∧
      (∀ X Y, Matrix.trace (Yᴴ * generator B L X) =
        Matrix.trace ((generatorAdjoint B L Y)ᴴ * X)) ∧
      (∀ X, generator B L (gamma (modularDiagonal m) X) =
        gamma (modularDiagonal m) (generatorAdjoint B L X)) ∧
      (∀ X, Matrix.trace (generator B L X) = 0) ∧
      generator B L (modularDiagonal m * modularDiagonal m) = 0 := by
  dsimp only
  have hB := thermalCompletion_hermitian m (jumpIntensity_hermitian L)
  have hSyl := thermalCompletion_sylvester m hm (jumpIntensity L)
  exact ⟨hB, generator_hilbertSchmidt hB L,
    generator_kms (modularDiagonal_hermitian m) hB L hL hSyl,
    generator_trace_preserving hB L,
    generator_stationary (modularDiagonal_hermitian m) hB L hL hSyl⟩

end Generator

lemma thermalCompletion_modular_sum (m : n → ℝ) (hm : ∀ i, 0 < m i)
    {L : Matrix n n ℂ} (hL : modularDiagonal m * Lᴴ = L * modularDiagonal m) :
    thermalCompletion m (L + Lᴴ) = (Complex.I / 2) • (Lᴴ - L) := by
  ext i j
  have hn : ((m i : ℂ) + m j) ≠ 0 := by
    norm_cast
    linarith [hm i, hm j]
  have h := congrFun (congrFun hL i) j
  simp only [modularDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply] at h
  simp only [thermalCompletion, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply]
  field_simp
  linear_combination -2 * h

/-- Equation (26), now for the actual diagonal-basis completion operator. -/
lemma positiveLift_centered_completion (m : n → ℝ) (hm : ∀ i, 0 < m i)
    {Q : Matrix n n ℂ} (hM : (modularDiagonal m).PosDef) (hQ : Q.PosSemidef) :
    thermalCompletion m ((centeredLift (modularDiagonal m) Q)ᴴ *
      centeredLift (modularDiagonal m) Q) =
      thermalCompletion m Q - centeringCorrection (modularDiagonal m) Q := by
  rw [centeredLift_intensity hM hQ, thermalCompletion_add, thermalCompletion_sub,
    thermalCompletion_smul, thermalCompletion_smul, thermalCompletion_one, smul_zero,
    add_zero]
  have hL : modularDiagonal m * (positiveLift (modularDiagonal m) Q)ᴴ =
      positiveLift (modularDiagonal m) Q * modularDiagonal m := by
    rw [positiveLift_modular hM hQ, positiveLift_mul hM]
  rw [thermalCompletion_modular_sum m hm hL]
  simp only [smul_smul, centeringCorrection]
  congr 1
  congr 1
  ring

/-- Scalar centering leaves the full corrected state-acting generator unchanged. -/
lemma generator_scalar_gauge (B L X : Matrix n n ℂ) (a : ℂ) (ha : star a = a) :
    generator B (fun _ : Unit ↦ L) X =
      generator (B - (Complex.I * a / 2) • (Lᴴ - L))
        (fun _ : Unit ↦ L - a • (1 : Matrix n n ℂ)) X := by
  simp only [generator, noiseMap, jumpIntensity, Finset.univ_unique, Finset.sum_singleton,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ha,
    mul_sub, sub_mul, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul]
  module_nf
  simp only [Complex.I_sq]
  module

lemma positiveLift_generator_gauge (m : n → ℝ) (hm : ∀ i, 0 < m i)
    {Q : Matrix n n ℂ} (hM : (modularDiagonal m).PosDef) (hQ : Q.PosSemidef)
    (X : Matrix n n ℂ) :
    generator (thermalCompletion m Q) (fun _ : Unit ↦ positiveLift (modularDiagonal m) Q) X =
      generator (thermalCompletion m
        ((centeredLift (modularDiagonal m) Q)ᴴ * centeredLift (modularDiagonal m) Q))
        (fun _ : Unit ↦ centeredLift (modularDiagonal m) Q) X := by
  rw [positiveLift_centered_completion m hm hM hQ]
  exact generator_scalar_gauge _ _ _ _ (traceMean_star hM hQ)

/-- The actual positive-square-root lift, its centered completion, and the complete generator join.
All hypotheses are positive masses and a positive matrix Q; closure/KMS/gauge are conclusions. -/
theorem positive_intensity_centered_kms [Nonempty n]
    (m : n → ℝ) (hm : ∀ i, 0 < m i) {Q : Matrix n n ℂ} (hQ : Q.PosDef) :
    let M := modularDiagonal m
    let L := positiveLift M Q
    let C := centeredLift M Q
    let B := thermalCompletion m Q
    let Bc := thermalCompletion m (Cᴴ * C)
    Lᴴ * L = Q ∧ Matrix.trace C = 0 ∧ B.IsHermitian ∧ Bc.IsHermitian ∧
      Bc = B - centeringCorrection M Q ∧
      (∀ X, generator B (fun _ : Unit ↦ L) X = generator Bc (fun _ : Unit ↦ C) X) ∧
      (∀ X Y, Matrix.trace (Yᴴ * generator Bc (fun _ : Unit ↦ C) X) =
        Matrix.trace ((generatorAdjoint Bc (fun _ : Unit ↦ C) Y)ᴴ * X)) ∧
      (∀ X, generator Bc (fun _ : Unit ↦ C) (gamma M X) =
        gamma M (generatorAdjoint Bc (fun _ : Unit ↦ C) X)) ∧
      (∀ X, Matrix.trace (generator Bc (fun _ : Unit ↦ C) X) = 0) ∧
      generator Bc (fun _ : Unit ↦ C) (M * M) = 0 := by
  dsimp only
  have hM := modularDiagonal_posDef m hm
  have hC := centeredLift_modular hM hQ.posSemidef
  have hc := diagonal_kms_completion m hm
    (fun _ : Unit ↦ centeredLift (modularDiagonal m) Q) (fun _ ↦ hC)
  simp only [jumpIntensity, Finset.univ_unique, Finset.sum_singleton] at hc
  obtain ⟨hBc, hAdj, hKMS, hTr, hStat⟩ := hc
  exact ⟨positiveLift_intensity hM hQ.posSemidef, centeredLift_trace _ _,
    thermalCompletion_hermitian m hQ.isHermitian, hBc,
    positiveLift_centered_completion m hm hM hQ.posSemidef,
    positiveLift_generator_gauge m hm hM hQ.posSemidef,
    hAdj, hKMS, hTr, hStat⟩


end C113
