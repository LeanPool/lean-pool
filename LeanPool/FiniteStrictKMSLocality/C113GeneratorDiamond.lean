/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113TraceIdeal
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalNoiseTail

/-! Finite-ancilla trace-norm bounds for actual forward GKSL generators. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Kronecker
namespace C113.SchattenOne
variable {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [Fintype m] [DecidableEq m]

/-- Left multiplication by the given matrix as a linear map. -/
def leftMulMap (A : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := fun X => A * X
  map_add' := by intros; simp [Matrix.mul_add]
  map_smul' := by intros; simp

/-- Right multiplication by the given matrix as a linear map. -/
def rightMulMap (A : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := fun X => X * A
  map_add' := by intros; simp [Matrix.add_mul]
  map_smul' := by intros; simp

/-- The Hamiltonian part of the generator as a linear map. -/
def coherentMap (B : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  -Complex.I • (leftMulMap B - rightMulMap B)

/-- The dissipative part of the generator as a linear map. -/
def dissipatorMap (L : k → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (C113.noiseOperator L).toLinearMap - (1 / 2 : ℂ) •
    (leftMulMap (C113.jumpIntensity L) + rightMulMap (C113.jumpIntensity L))

/-- The state-acting GKSL generator as a linear map. -/
def generatorMap (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := coherentMap B + dissipatorMap L

@[simp] theorem generatorMap_apply (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) : generatorMap B L X = C113.generator B L X := by
  dsimp [generatorMap, coherentMap, dissipatorMap, leftMulMap, rightMulMap,
    C113.generator, C113.noiseMap]
  abel

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma matrixAmplification_add (F G : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    C113.matrixAmplification (F + G) X =
      C113.matrixAmplification F X + C113.matrixAmplification G X := by ext a b; rfl

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma matrixAmplification_sub (F G : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    C113.matrixAmplification (F - G) X =
      C113.matrixAmplification F X - C113.matrixAmplification G X := by ext a b; rfl

lemma matrixAmplification_leftMul (A : Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    C113.matrixAmplification (leftMulMap A) X = (A ⊗ₖ (1 : Matrix m m ℂ)) * X := by
  ext ⟨a,u⟩ ⟨b,v⟩
  let Y : Matrix n n ℂ := Matrix.of (fun i j ↦ X (i, u) (j, v))
  change (A * Y) a b = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Y]

lemma matrixAmplification_rightMul (A : Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    C113.matrixAmplification (rightMulMap A) X = X * (A ⊗ₖ (1 : Matrix m m ℂ)) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  let Y : Matrix n n ℂ := Matrix.of (fun i j ↦ X (i, u) (j, v))
  change (Y * A) a b = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, Y]

theorem leftMul_amplification_norm_le (A : Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    norm (C113.matrixAmplification (leftMulMap A) X) ≤ ‖A‖ * norm X := by
  rw [matrixAmplification_leftMul]
  exact (norm_mul_left_le _ _).trans
    (mul_le_mul_of_nonneg_right (opNorm_kronecker_one_le A) (norm_nonneg X))

theorem rightMul_amplification_norm_le (A : Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    norm (C113.matrixAmplification (rightMulMap A) X) ≤ ‖A‖ * norm X := by
  rw [matrixAmplification_rightMul]
  exact (norm_mul_right_le _ _).trans
    (mul_le_mul_of_nonneg_right (opNorm_kronecker_one_le A) (norm_nonneg X))

lemma norm_neg (X : Matrix n n ℂ) : norm (-X) = norm X := by
  simpa using norm_smul (-1) X

lemma norm_sub_le_all_matrices (X Y : Matrix n n ℂ) :
    norm (X - Y) ≤ norm X + norm Y := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_all_matrices X (-Y)

theorem coherent_amplification_norm_le (B : Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    norm (C113.matrixAmplification (coherentMap B) X) ≤ 2 * ‖B‖ * norm X := by
  rw [coherentMap, matrixAmplification_smul, matrixAmplification_sub, norm_smul]
  simp only [_root_.norm_neg, Complex.norm_I, one_mul]
  have h := norm_sub_le_all_matrices
    (C113.matrixAmplification (leftMulMap B) X) (C113.matrixAmplification (rightMulMap B) X)
  have h1 := leftMul_amplification_norm_le B X
  have h2 := rightMul_amplification_norm_le B X
  linarith

theorem dissipator_amplification_norm_le (L : k → Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    norm (C113.matrixAmplification (dissipatorMap L) X) ≤
      2 * ‖C113.jumpIntensity L‖ * norm X := by
  rw [dissipatorMap, matrixAmplification_sub, matrixAmplification_smul,
    matrixAmplification_add]
  have h := norm_sub_le_all_matrices
    (C113.matrixAmplification (C113.noiseOperator L).toLinearMap X)
    ((1 / 2 : ℂ) • (C113.matrixAmplification (leftMulMap (C113.jumpIntensity L)) X +
      C113.matrixAmplification (rightMulMap (C113.jumpIntensity L)) X))
  rw [norm_smul] at h
  norm_num only [_root_.norm_div, norm_one, Complex.norm_ofNat] at h
  have h1 := C113.SchattenOne.noiseMap_amplification_norm_le L X
  change norm (C113.matrixAmplification (C113.noiseOperator L).toLinearMap X) ≤ _ at h1
  have h2 := leftMul_amplification_norm_le (C113.jumpIntensity L) X
  have h3 := rightMul_amplification_norm_le (C113.jumpIntensity L) X
  have h4 := norm_add_le_all_matrices
    (C113.matrixAmplification (leftMulMap (C113.jumpIntensity L)) X)
    (C113.matrixAmplification (rightMulMap (C113.jumpIntensity L)) X)
  linarith

theorem generator_amplification_norm_le (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    norm (C113.matrixAmplification (generatorMap B L) X) ≤
      (2 * ‖B‖ + 2 * ‖C113.jumpIntensity L‖) * norm X := by
  rw [generatorMap, matrixAmplification_add]
  exact (norm_add_le_all_matrices _ _).trans (by
    have h1 := coherent_amplification_norm_le B X
    have h2 := dissipator_amplification_norm_le L X
    linarith)

theorem generator_diamondValues_bddAbove (B : Matrix n n ℂ) (L : k → Matrix n n ℂ) :
    BddAbove (diamondValues (generatorMap B L)) := by
  refine ⟨2 * ‖B‖ + 2 * ‖C113.jumpIntensity L‖, ?_⟩
  rintro r ⟨m, X, hX, rfl⟩
  exact (generator_amplification_norm_le B L X).trans
    (mul_le_of_le_one_right (by positivity) hX)

end C113.SchattenOne
