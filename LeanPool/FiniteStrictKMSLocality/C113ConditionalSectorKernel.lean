/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113FaithfulFixedAlgebra
public import Mathlib.Data.Matrix.Block

/-!
DRE20/BR12 §4, in the physical control-eigenbasis decomposition H_bulk ⊕ H_bulk.
The actual conditional jumps are diag(lPlus,0), diag(0,lMinus), not scalar surrogates.
The normalized DRE16 CAR eliminates cross-sector coherence. The conclusion leaves
both conditional fixed kernels explicit; no sector scalarity or gap is assumed.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113
namespace ConditionalSectors

variable {b : Type*} [Fintype b] [DecidableEq b]

local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

/-- Assemble the matrix acting by the two given operators on the two sectors. -/
def sectorDiagonal (A D : BulkOp) : SpinOp := Matrix.fromBlocks A 0 0 D

/-- Orthogonal projector onto the plus sector. -/
def plusProjection : SpinOp := sectorDiagonal 1 0

/-- Exactly the two conditional physical jumps in DRE20 equation (7), in sector order. -/
def conditionalJumps (lPlus lMinus : BulkOp) : Bool → SpinOp
  | true => sectorDiagonal lPlus 0
  | false => sectorDiagonal 0 lMinus

omit [DecidableEq b] [Fintype b] in
@[simp] lemma sectorDiagonal_zero : sectorDiagonal (0 : BulkOp) 0 = 0 := by
  simp [sectorDiagonal]

omit [DecidableEq b] [Fintype b] in
@[simp] lemma sectorDiagonal_add (A D A' D' : BulkOp) :
    sectorDiagonal A D + sectorDiagonal A' D' = sectorDiagonal (A + A') (D + D') := by
  simp [sectorDiagonal, Matrix.fromBlocks_add]

omit [DecidableEq b] [Fintype b] in
@[simp] lemma sectorDiagonal_neg (A D : BulkOp) :
    -sectorDiagonal A D = sectorDiagonal (-A) (-D) := by
  simp [sectorDiagonal, Matrix.fromBlocks_neg]

omit [DecidableEq b] [Fintype b] in
@[simp] lemma sectorDiagonal_sub (A D A' D' : BulkOp) :
    sectorDiagonal A D - sectorDiagonal A' D' = sectorDiagonal (A - A') (D - D') := by
  simp only [sub_eq_add_neg, sectorDiagonal_neg, sectorDiagonal_add]

omit [DecidableEq b] [Fintype b] in
@[simp] lemma sectorDiagonal_smul (z : ℂ) (A D : BulkOp) :
    z • sectorDiagonal A D = sectorDiagonal (z • A) (z • D) := by
  simp [sectorDiagonal, Matrix.fromBlocks_smul]

omit [DecidableEq b] in
@[simp] lemma sectorDiagonal_mul (A D A' D' : BulkOp) :
    sectorDiagonal A D * sectorDiagonal A' D' = sectorDiagonal (A * A') (D * D') := by
  simp [sectorDiagonal, Matrix.fromBlocks_multiply]

omit [DecidableEq b] [Fintype b] in
@[simp] lemma sectorDiagonal_conjTranspose (A D : BulkOp) :
    (sectorDiagonal A D)ᴴ = sectorDiagonal Aᴴ Dᴴ := by
  simp [sectorDiagonal, Matrix.fromBlocks_conjTranspose]

omit [DecidableEq b] [Fintype b] in
lemma sectorDiagonal_hermitian {A D : BulkOp} (hA : A.IsHermitian)
    (hD : D.IsHermitian) : (sectorDiagonal A D).IsHermitian := by
  change (sectorDiagonal A D)ᴴ = sectorDiagonal A D
  rw [sectorDiagonal_conjTranspose, hA.eq, hD.eq]

/-- The normalized physical bulk CAR makes the sector projector a jump polynomial. -/
lemma conditionalJump_plus_CAR {lPlus : BulkOp}
    (hCAR : lPlus * lPlusᴴ + lPlusᴴ * lPlus = (2 : ℂ) • (1 : BulkOp)) :
    sectorDiagonal lPlus 0 * (sectorDiagonal lPlus 0)ᴴ +
      (sectorDiagonal lPlus 0)ᴴ * sectorDiagonal lPlus 0 =
        (2 : ℂ) • plusProjection := by
  simp [plusProjection, hCAR]

omit [DecidableEq b] in
/-- Pure matrix consequence of the CAR; it does not assert fixedness or scalarity. -/
lemma commutes_projector_of_CAR {J P X : SpinOp}
    (hCAR : J * Jᴴ + Jᴴ * J = (2 : ℂ) • P)
    (hJ : J * X = X * J) (hJstar : Jᴴ * X = X * Jᴴ) :
    P * X = X * P := by
  have hprod₁ : J * Jᴴ * X = X * (J * Jᴴ) := by
    calc
      J * Jᴴ * X = J * (Jᴴ * X) := Matrix.mul_assoc _ _ _
      _ = J * (X * Jᴴ) := by rw [hJstar]
      _ = (J * X) * Jᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (X * J) * Jᴴ := by rw [hJ]
      _ = X * (J * Jᴴ) := Matrix.mul_assoc _ _ _
  have hprod₂ : Jᴴ * J * X = X * (Jᴴ * J) := by
    calc
      Jᴴ * J * X = Jᴴ * (J * X) := Matrix.mul_assoc _ _ _
      _ = Jᴴ * (X * J) := by rw [hJ]
      _ = (Jᴴ * X) * J := (Matrix.mul_assoc _ _ _).symm
      _ = (X * Jᴴ) * J := by rw [hJstar]
      _ = X * (Jᴴ * J) := Matrix.mul_assoc _ _ _
  have hc : (J * Jᴴ + Jᴴ * J) * X = X * (J * Jᴴ + Jᴴ * J) := by
    rw [add_mul, mul_add, hprod₁, hprod₂]
  rw [hCAR] at hc
  have hz : (2 : ℂ) • (P * X - X * P) = 0 := by
    simpa only [smul_sub, smul_mul_assoc, mul_smul_comm] using sub_eq_zero.mpr hc
  exact sub_eq_zero.mp <| (smul_eq_zero.mp hz).resolve_left (by norm_num)

lemma blockDiagonal_of_commutes_plusProjection {X : SpinOp}
    (hP : plusProjection * X = X * plusProjection) :
    X = sectorDiagonal X.toBlocks₁₁ X.toBlocks₂₂ := by
  rw [← Matrix.fromBlocks_toBlocks X] at hP
  simp only [plusProjection, sectorDiagonal, Matrix.fromBlocks_multiply,
    one_mul, mul_one, zero_mul, mul_zero, add_zero] at hP
  have hb := Matrix.fromBlocks_inj.mp hP
  calc
    X = Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks X).symm
    _ = sectorDiagonal X.toBlocks₁₁ X.toBlocks₂₂ := by
      rw [hb.2.1, ← hb.2.2.1]
      rfl

/-- Source §4 cross-block exclusion from actual GKSL fixedness and the normalized CAR. -/
theorem fixed_conditional_has_no_cross_blocks {B ρ : SpinOp} (hB : B.IsHermitian)
    (lPlus lMinus : BulkOp) (hρ : ρ.PosDef)
    (hstat : generator B (conditionalJumps lPlus lMinus) ρ = 0)
    (hCAR : lPlus * lPlusᴴ + lPlusᴴ * lPlus = (2 : ℂ) • (1 : BulkOp))
    {X : SpinOp} (hX : generatorAdjoint B (conditionalJumps lPlus lMinus) X = 0) :
    X = sectorDiagonal X.toBlocks₁₁ X.toBlocks₂₂ := by
  have hc := (generatorAdjoint_fixed_iff_commutes hB
    (conditionalJumps lPlus lMinus) hρ hstat X).mp hX
  apply blockDiagonal_of_commutes_plusProjection
  apply commutes_projector_of_CAR (conditionalJump_plus_CAR hCAR)
  · exact hc.2.1 true
  · exact hc.2.2 true

omit [DecidableEq b] in
/-- The diagonal restriction is the pair of actual single-jump conditional generators. -/
lemma generatorAdjoint_sectorDiagonal (BPlus BMinus lPlus lMinus A D : BulkOp) :
    generatorAdjoint (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus)
        (sectorDiagonal A D) =
      sectorDiagonal (generatorAdjoint BPlus (fun _ : Unit ↦ lPlus) A)
        (generatorAdjoint BMinus (fun _ : Unit ↦ lMinus) D) := by
  simp [generatorAdjoint, noiseAdjoint, jumpIntensity,
    conditionalJumps]

/-- Exact kernel decomposition, deliberately retaining the two non-scalar conditional kernels. -/
theorem fixed_conditional_iff_diagonal_fixed {BPlus BMinus : BulkOp}
    (hBPlus : BPlus.IsHermitian) (hBMinus : BMinus.IsHermitian) (lPlus lMinus : BulkOp)
    {ρ : SpinOp} (hρ : ρ.PosDef)
    (hstat : generator (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus) ρ = 0)
    (hCAR : lPlus * lPlusᴴ + lPlusᴴ * lPlus = (2 : ℂ) • (1 : BulkOp)) (X : SpinOp) :
    generatorAdjoint (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus) X = 0 ↔
      ∃ A D : BulkOp, X = sectorDiagonal A D ∧
        generatorAdjoint BPlus (fun _ : Unit ↦ lPlus) A = 0 ∧
        generatorAdjoint BMinus (fun _ : Unit ↦ lMinus) D = 0 := by
  constructor
  · intro hX
    have hdiag := fixed_conditional_has_no_cross_blocks
      (sectorDiagonal_hermitian hBPlus hBMinus) lPlus lMinus hρ hstat hCAR hX
    refine ⟨X.toBlocks₁₁, X.toBlocks₂₂, hdiag, ?_, ?_⟩
    · have hh := hX
      rw [hdiag, generatorAdjoint_sectorDiagonal] at hh
      ext i j
      have h := congrFun (congrFun hh (Sum.inl i)) (Sum.inl j)
      simpa only [sectorDiagonal, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply] using h
    · have hh := hX
      rw [hdiag, generatorAdjoint_sectorDiagonal] at hh
      ext i j
      have h := congrFun (congrFun hh (Sum.inr i)) (Sum.inr j)
      simpa only [sectorDiagonal, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] using h
  · rintro ⟨A, D, rfl, hA, hD⟩
    rw [generatorAdjoint_sectorDiagonal, hA, hD, sectorDiagonal_zero]


end ConditionalSectors
end C113
