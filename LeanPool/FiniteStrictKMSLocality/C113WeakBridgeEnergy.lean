/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ConditionalSectorKernel

/-!
DRE20/BR12 §5: the literal modularly symmetrized control flip and its
strictly positive Dirichlet energy on the final sector projector.
This module does not assume a spectral gap, modular covariance, or scalarity.
The positivity result uses actual forward stationarity and the actual GKSL
formula. The separate I16 contract is used only for a joint-fixed-kernel result.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

omit [DecidableEq n] in
/-- The actual stationary GKSL carré-du-champ identity on a commuting projection.
The energy is a weighted trace, with no assumed Dirichlet or gap conclusion. -/
theorem stationary_projection_energy {B ρ P : Matrix n n ℂ}
    (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    (hstat : generator B L ρ = 0) (hP : P.IsHermitian) (hPP : P * P = P)
    (hPρ : P * ρ = ρ * P) :
    -Matrix.trace (ρ * (P * generatorAdjoint B L P)) =
      (1 / 2 : ℂ) * ∑ a, Matrix.trace (ρ *
        ((L a * P - P * L a)ᴴ * (L a * P - P * L a))) := by
  have hc := generatorAdjoint_carre B L P
  simp only [hP.eq, hPP] at hc
  have ht := congrArg (fun Z : Matrix n n ℂ ↦ Matrix.trace (ρ * Z)) hc
  have hcyc : Matrix.trace (ρ * (generatorAdjoint B L P * P)) =
      Matrix.trace (ρ * (P * generatorAdjoint B L P)) := by
    calc
      _ = Matrix.trace (P * ρ * generatorAdjoint B L P) := by
        simpa only [Matrix.mul_assoc] using
          Matrix.trace_mul_cycle ρ (generatorAdjoint B L P) P
      _ = _ := by rw [hPρ, Matrix.mul_assoc]
  simp only [mul_sub, Matrix.trace_sub, Matrix.mul_sum, Matrix.trace_sum,
    stationary_trace_generatorAdjoint hB L hstat P, hcyc] at ht
  simp only [mul_sub, Matrix.trace_sub]
  linear_combination (1 / 2 : ℂ) * ht

namespace WeakBridge

open ConditionalSectors

variable {b : Type*} [Fintype b] [DecidableEq b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

/-- Physical control flip in the control-eigenbasis. -/
def controlFlip : SpinOp := Matrix.fromBlocks 0 1 1 0

/-- The off-diagonal block in DRE20 (14), before the fixed normalization Λ. -/
noncomputable def flipBlock (A B : BulkOp) : BulkOp :=
  (1 / 2 : ℂ) • (1 + A * B⁻¹)

/-- The literal weak bridge F(0), in bulk⊕bulk sector coordinates. -/
noncomputable def rawBridge (A B : BulkOp) : SpinOp :=
  Matrix.fromBlocks 0 (flipBlock A B) (flipBlock B A) 0

/-- A fixed nonzero real normalization; the source sets r=1/Λ. -/
noncomputable def bridge (A B : BulkOp) (r : ℝ) : SpinOp :=
  (r : ℂ) • rawBridge A B

lemma sectorDiagonal_inv {A B : BulkOp} (hA : A.PosDef) (hB : B.PosDef) :
    (sectorDiagonal A B)⁻¹ = sectorDiagonal A⁻¹ B⁻¹ := by
  let _ := hA.isUnit.invertible
  let _ := hB.isUnit.invertible
  apply Matrix.inv_eq_right_inv
  simp only [sectorDiagonal_mul, Matrix.mul_inv_of_invertible]
  exact Matrix.fromBlocks_one

omit [DecidableEq b] [Fintype b] in
/-- Positive sector modular matrices give an actual positive total modular matrix. -/
lemma sectorDiagonal_posDef [Finite b] {A B : BulkOp} (hA : A.PosDef) (hB : B.PosDef) :
    (sectorDiagonal A B).PosDef := by
  classical
  let _ := Fintype.ofFinite b
  let S : SpinOp := sectorDiagonal (CFC.sqrt A) (CFC.sqrt B)
  have hS : S.IsHermitian := sectorDiagonal_hermitian
    (CFC.sqrt_nonneg A).posSemidef.isHermitian
    (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hSS : S * S = sectorDiagonal A B := by
    simp only [S, sectorDiagonal_mul, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  have hM : (sectorDiagonal A B).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self S
    rwa [hS.eq, hSS] at h
  apply hM.posDef_iff_isUnit.mpr
  let _ := hA.isUnit.invertible
  let _ := hB.isUnit.invertible
  refine ⟨⟨sectorDiagonal A B, sectorDiagonal A⁻¹ B⁻¹, ?_, ?_⟩, rfl⟩
  · simp only [sectorDiagonal_mul, Matrix.mul_inv_of_invertible]
    exact Matrix.fromBlocks_one
  · simp only [sectorDiagonal_mul, Matrix.inv_mul_of_invertible]
    exact Matrix.fromBlocks_one

/-- Exact equality with modular symmetrization of X_n. -/
theorem rawBridge_eq_modular_symmetrization {A B : BulkOp}
    (hA : A.PosDef) (hB : B.PosDef) :
    rawBridge A B = (1 / 2 : ℂ) •
      (controlFlip + sectorDiagonal A B * controlFlipᴴ * (sectorDiagonal A B)⁻¹) := by
  rw [sectorDiagonal_inv hA hB]
  simp [rawBridge, flipBlock, controlFlip, sectorDiagonal,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.fromBlocks_smul]

/-- The source's positive-matrix argument is exact and needs no numerical rank test. -/
lemma one_add_ratio_isUnit {A B : BulkOp} (hA : A.PosDef) (hB : B.PosDef) :
    IsUnit (1 + A * B⁻¹) := by
  let _ := hB.isUnit.invertible
  have heq : 1 + A * B⁻¹ = (A + B) * B⁻¹ := by
    rw [add_mul, Matrix.mul_inv_of_invertible, add_comm]
  rw [heq]
  exact (hA.add hB).isUnit.mul hB.inv.isUnit

lemma flipBlock_ne_zero [Nonempty b] {A B : BulkOp} (hA : A.PosDef) (hB : B.PosDef) :
    flipBlock A B ≠ 0 := by
  intro hz
  have hr : 1 + A * B⁻¹ = 0 :=
    (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact (one_add_ratio_isUnit hA hB).ne_zero hr

lemma rawBridge_modular {A B : BulkOp} (hA : A.PosDef) (hB : B.PosDef) :
    sectorDiagonal A B * (rawBridge A B)ᴴ = rawBridge A B * sectorDiagonal A B := by
  let _ := hA.isUnit.invertible
  let _ := hB.isUnit.invertible
  simp [rawBridge, flipBlock, sectorDiagonal, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    hA.isHermitian.eq, hB.isHermitian.eq,
    hA.isHermitian.inv.eq, hB.isHermitian.inv.eq,
    Matrix.mul_assoc, mul_add, add_mul, smul_add, add_comm]

lemma bridge_modular {A B : BulkOp} (hA : A.PosDef) (hB : B.PosDef) (r : ℝ) :
    sectorDiagonal A B * (bridge A B r)ᴴ = bridge A B r * sectorDiagonal A B := by
  simpa only [bridge, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm] using
      congrArg (fun X : SpinOp ↦ (r : ℂ) • X) (rawBridge_modular hA hB)

lemma bridge_trace (A B : BulkOp) (r : ℝ) : Matrix.trace (bridge A B r) = 0 := by
  simp [bridge, rawBridge, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

omit [Fintype b] in
@[simp] lemma plusProjection_hermitian : (plusProjection : SpinOp).IsHermitian := by
  exact sectorDiagonal_hermitian Matrix.isHermitian_one Matrix.isHermitian_zero

@[simp] lemma plusProjection_idempotent :
    (plusProjection : SpinOp) * plusProjection = plusProjection := by
  simp [plusProjection]

lemma bridge_does_not_commute [Nonempty b] {A B : BulkOp}
    (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : r ≠ 0) :
    bridge A B r * plusProjection - plusProjection * bridge A B r ≠ 0 := by
  intro hz
  have h := congrArg Matrix.toBlocks₁₂ (sub_eq_zero.mp hz)
  have hblock : (r : ℂ) • flipBlock A B = 0 := by
    simpa [bridge, rawBridge, plusProjection, sectorDiagonal,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] using h.symm
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  exact flipBlock_ne_zero hA hB <| (smul_eq_zero.mp hblock).resolve_left hr'

/-- DRE20 equation (15), with actual GKSL stationarity and the source bridge.
ρ is the actual faithful stationary state; it commutes with the sector projector.
The equality is weighted-trace exact, and strict positivity is kernel verified. -/
theorem bridge_projection_energy_pos [Nonempty b] {A B : BulkOp}
    (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : r ≠ 0)
    {C ρ : SpinOp} (hC : C.IsHermitian) (hρ : ρ.PosDef)
    (hstat : generator C (fun _ : Unit ↦ bridge A B r) ρ = 0)
    (hPρ : plusProjection * ρ = ρ * plusProjection) :
    -Matrix.trace (ρ * (plusProjection *
      generatorAdjoint C (fun _ : Unit ↦ bridge A B r) plusProjection)) =
        (1 / 2 : ℂ) * Matrix.trace (ρ *
          ((bridge A B r * plusProjection - plusProjection * bridge A B r)ᴴ *
           (bridge A B r * plusProjection - plusProjection * bridge A B r))) ∧
    0 < -Matrix.trace (ρ * (plusProjection *
      generatorAdjoint C (fun _ : Unit ↦ bridge A B r) plusProjection)) := by
  have he := stationary_projection_energy hC (fun _ : Unit ↦ bridge A B r)
    hstat plusProjection_hermitian plusProjection_idempotent hPρ
  simp only [Finset.univ_unique, Finset.sum_singleton] at he
  refine ⟨he, ?_⟩
  rw [he]
  have hn := faithful_trace_gram_nonneg hρ
    (bridge A B r * plusProjection - plusProjection * bridge A B r)
  have hz : Matrix.trace (ρ *
      ((bridge A B r * plusProjection - plusProjection * bridge A B r)ᴴ *
       (bridge A B r * plusProjection - plusProjection * bridge A B r))) ≠ 0 := by
    intro ht
    exact bridge_does_not_commute hA hB hr <|
      (faithful_trace_gram_eq_zero_iff hρ _).mp ht
  have hp := lt_of_le_of_ne hn (Ne.symm hz)
  exact mul_pos (by norm_num) hp

/-- KMS form of the source energy statement. Compatibility and the explicit
Sylvester equation imply KMS symmetry and faithful stationarity; they are not
replaced by an assumed energy positivity or gap. M is the literal block modular
matrix, with arbitrary positive sector weights already included in A and B. -/
theorem completed_bridge_kms_energy_pos [Nonempty b] {A B : BulkOp}
    (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : r ≠ 0)
    {C : SpinOp} (hC : C.IsHermitian)
    (hSyl : C * sectorDiagonal A B + sectorDiagonal A B * C =
      (Complex.I / 2) •
        (jumpIntensity (fun _ : Unit ↦ bridge A B r) * sectorDiagonal A B -
         sectorDiagonal A B * jumpIntensity (fun _ : Unit ↦ bridge A B r))) :
    (∀ X, generator C (fun _ : Unit ↦ bridge A B r) (gamma (sectorDiagonal A B) X) =
      gamma (sectorDiagonal A B) (generatorAdjoint C (fun _ : Unit ↦ bridge A B r) X)) ∧
    generator C (fun _ : Unit ↦ bridge A B r)
      (sectorDiagonal A B * sectorDiagonal A B) = 0 ∧
    0 < -Matrix.trace (sectorDiagonal A B * plusProjectionᴴ * sectorDiagonal A B *
      generatorAdjoint C (fun _ : Unit ↦ bridge A B r) plusProjection) := by
  let M : SpinOp := sectorDiagonal A B
  have hM : M.PosDef := sectorDiagonal_posDef hA hB
  have hmod := bridge_modular hA hB r
  have hstat := generator_stationary hM.isHermitian hC
    (fun _ : Unit ↦ bridge A B r) (fun _ ↦ hmod) hSyl
  have hρ : (M * M).PosDef := by
    simpa only [hM.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self M hM.mulVec_injective
  have hPρ : plusProjection * (M * M) = (M * M) * plusProjection := by
    simp [M, plusProjection, sectorDiagonal_mul]
  have he := (bridge_projection_energy_pos hA hB hr hC hρ hstat hPρ).2
  refine ⟨generator_kms hM.isHermitian hC (fun _ : Unit ↦ bridge A B r)
    (fun _ ↦ hmod) hSyl, hstat, ?_⟩
  have hmetric : M * plusProjectionᴴ * M = (M * M) * plusProjection := by
    simp [M, plusProjection, sectorDiagonal_mul]
  rw [hmetric, Matrix.mul_assoc]
  exact he


end WeakBridge
end C113
