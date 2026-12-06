/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113WeakBridgeEnergy

/-! DRE20/BR12: constructive general-basis positive-modular Sylvester completion.
The accepted diagonal formula is transported through a Hermitian spectral basis;
no target gap, sector scalarity, or physical Ising sampler is assumed. -/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

private theorem unitary_conjugate_mul (U X Y : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) :
    (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
  calc
    (U * X * Uᴴ) * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ := by
      simp only [Matrix.mul_assoc]
    _ = U * (X * Y) * Uᴴ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private theorem unitary_conjugate_sylvester
    (U D Bd Qd : Matrix n n ℂ) (hU : Uᴴ * U = 1)
    (hSyl : Bd * D + D * Bd =
      (Complex.I / 2) • (Qd * D - D * Qd)) :
    (U * Bd * Uᴴ) * (U * D * Uᴴ) +
        (U * D * Uᴴ) * (U * Bd * Uᴴ) =
      (Complex.I / 2) •
        ((U * Qd * Uᴴ) * (U * D * Uᴴ) -
          (U * D * Uᴴ) * (U * Qd * Uᴴ)) := by
  rw [unitary_conjugate_mul U Bd D hU,
      unitary_conjugate_mul U D Bd hU,
      unitary_conjugate_mul U Qd D hU,
      unitary_conjugate_mul U D Qd hU]
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub, hSyl]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq n] in
/-- Every finite positive modular matrix has an explicit Hermitian coherent
completion for the exact GKSL Sylvester equation. This removes the diagonal-
basis prerequisite without assuming the desired spectral gap or scalarity. -/
theorem exists_hermitian_sylvester_of_posDef
    {M : Matrix n n ℂ} (hM : M.PosDef) (Q : Matrix n n ℂ)
    (hQ : Q.IsHermitian) :
    ∃ B : Matrix n n ℂ, B.IsHermitian ∧
      B * M + M * B =
        (Complex.I / 2) • (Q * M - M * Q) := by
  classical
  let V := hM.isHermitian.eigenvectorUnitary
  let U : Matrix n n ℂ := V
  let m : n → ℝ := hM.isHermitian.eigenvalues
  let D : Matrix n n ℂ := modularDiagonal m
  let Qd : Matrix n n ℂ := Uᴴ * Q * U
  let Bd : Matrix n n ℂ := thermalCompletion m Qd
  have hm : ∀ i, 0 < m i := hM.eigenvalues_pos
  have hU : Uᴴ * U = 1 := by
    change (V : Matrix n n ℂ)ᴴ * V = 1
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self V
  have hU' : U * Uᴴ = 1 := by
    change (V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ = 1
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self V
  have hMdecomp : M = U * D * Uᴴ := by
    change M = (V : Matrix n n ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) *
      (V : Matrix n n ℂ)ᴴ
    simpa only [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hQd : Qd.IsHermitian := by
    exact isHermitian_conjTranspose_mul_mul U hQ
  have hBd : Bd.IsHermitian := thermalCompletion_hermitian m hQd
  have hSyl : Bd * D + D * Bd =
      (Complex.I / 2) • (Qd * D - D * Qd) :=
    thermalCompletion_sylvester m hm Qd
  have hQdecomp : Q = U * Qd * Uᴴ := by
    calc
      Q = (U * Uᴴ) * Q * (U * Uᴴ) := by rw [hU']; simp
      _ = U * (Uᴴ * Q * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Qd * Uᴴ := rfl
  refine ⟨U * Bd * Uᴴ, isHermitian_mul_mul_conjTranspose U hBd, ?_⟩
  rw [hMdecomp, hQdecomp]
  exact unitary_conjugate_sylvester U D Bd Qd hU hSyl

omit [DecidableEq n] in
/-- The general-basis completion is directly composable with the actual
strict-KMS and faithful M²-stationarity interface for modularly fixed jumps. -/
theorem exists_kms_completion_of_posDef
    {M : Matrix n n ℂ} (hM : M.PosDef)
    (L : k → Matrix n n ℂ)
    (hL : ∀ a, M * (L a)ᴴ = L a * M) :
    ∃ B : Matrix n n ℂ, B.IsHermitian ∧
      (∀ X, generator B L (gamma M X) = gamma M (generatorAdjoint B L X)) ∧
      generator B L (M * M) = 0 := by
  obtain ⟨B,hB,hSyl⟩ := exists_hermitian_sylvester_of_posDef hM
    (jumpIntensity L) (jumpIntensity_hermitian L)
  refine ⟨B,hB,?_,?_⟩
  · exact generator_kms hM.isHermitian hB L hL hSyl
  · exact generator_stationary hM.isHermitian hB L hL hSyl

end C113

namespace C113.WeakBridge
open C113.ConditionalSectors
variable {b : Type*} [Fintype b] [DecidableEq b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

/-- The actual modularly symmetrized weak bridge admits a Hermitian coherent
completion with KMS symmetry, faithful M² stationarity, and strictly positive
sector-projection energy. Unlike the prior checkpoint, the Sylvester solution
is constructed from positive A,B rather than supplied as a hypothesis. -/
theorem exists_completed_bridge_kms_energy_pos [Nonempty b]
    {A B : BulkOp} (hA : A.PosDef) (hB : B.PosDef)
    {r : ℝ} (hr : r ≠ 0) :
    ∃ C : SpinOp, C.IsHermitian ∧
      (∀ X, C113.generator C (fun _ : Unit ↦ bridge A B r)
          (C113.gamma (sectorDiagonal A B) X) =
        C113.gamma (sectorDiagonal A B)
          (C113.generatorAdjoint C (fun _ : Unit ↦ bridge A B r) X)) ∧
      C113.generator C (fun _ : Unit ↦ bridge A B r)
        (sectorDiagonal A B * sectorDiagonal A B) = 0 ∧
      0 < -Matrix.trace (sectorDiagonal A B * plusProjectionᴴ * sectorDiagonal A B *
        C113.generatorAdjoint C (fun _ : Unit ↦ bridge A B r) plusProjection) := by
  have hM := sectorDiagonal_posDef hA hB
  obtain ⟨C,hC,hSyl⟩ := C113.exists_hermitian_sylvester_of_posDef hM
    (C113.jumpIntensity (fun _ : Unit ↦ bridge A B r))
    (C113.jumpIntensity_hermitian (fun _ : Unit ↦ bridge A B r))
  obtain ⟨hK,hS,hE⟩ := completed_bridge_kms_energy_pos hA hB hr hC hSyl
  exact ⟨C,hC,hK,hS,hE⟩

end C113.WeakBridge
