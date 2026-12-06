/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Tactic.Module
public import LeanPool.FiniteStrictKMSLocality.C113SectorI16BaseBridgeJoin

/-! Finite conditional strict-KMS base and bridge, from C113 DRE20 BR12.
The input is finite sector data. The conclusion uses the actual block jumps,
weak bridge and strict-KMS metric for those data. -/

@[expose] public section

namespace C113Pilot

open Matrix Module
open scoped MatrixOrder ComplexOrder Kronecker

section Coordinates

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- Total jump intensity obtained by summing the jump Gram matrices. -/
noncomputable def jumpIntensity (L : k → Matrix n n ℂ) : Matrix n n ℂ := ∑ a, (L a)ᴴ * L a


/-- Heisenberg adjoint of the noise map. -/
noncomputable def noiseAdjoint (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a, (L a)ᴴ * X * L a

/-- Actual trace-Hilbert-Schmidt adjoint expression, under Hermitian B. -/
noncomputable def generatorAdjoint (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • (B * X - X * B) + noiseAdjoint L X -
    (1 / 2 : ℂ) • (jumpIntensity L * X + X * jumpIntensity L)

/-- The actual Heisenberg GKSL expression as a linear endomorphism. -/
noncomputable def generatorAdjointLinear (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := generatorAdjoint B L
  map_add' := by
    intro X Y
    simp only [generatorAdjoint, noiseAdjoint, Matrix.mul_add,
      Matrix.add_mul, Finset.sum_add_distrib, smul_add]
    module
  map_smul' := by
    intro a X
    change generatorAdjoint B L (a • X) = a • generatorAdjoint B L X
    simp only [generatorAdjoint, noiseAdjoint, Matrix.mul_smul,
      Matrix.smul_mul, Finset.smul_sum, smul_add, smul_sub]
    module

/-- Column-major matrix-unit basis used by `Matrix.vec`. -/
noncomputable def matrixVecBasis : Basis (n × n) ℂ (Matrix n n ℂ) :=
  (Matrix.stdBasis ℂ n n).reindex (Equiv.prodComm n n)

/-- The actual generator in column-major vectorization. -/
noncomputable def generatorVecCoordinate (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  LinearMap.toMatrix (matrixVecBasis (n := n)) (matrixVecBasis (n := n))
    (generatorAdjointLinear B L)

/-- Exact positive KMS coordinate metric associated to faithful M. -/
noncomputable def kmsCoordinateMetric (M : Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ := Mᵀ ⊗ₖ M

/-- The actual strict-KMS Dirichlet coordinate matrix, obtained by
hermitizing the full Heisenberg superoperator with the exact positive
Kronecker metric of faithful M. -/
noncomputable def kmsDirichletCoordinate (M B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  -(CFC.sqrt (kmsCoordinateMetric M) * generatorVecCoordinate B L *
      (CFC.sqrt (kmsCoordinateMetric M))⁻¹)

end Coordinates

section Sectors

variable {b : Type*} [Fintype b] [DecidableEq b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

/-- Assemble the matrix acting by the two given operators on the two sectors. -/
def sectorDiagonal (A D : BulkOp) : SpinOp := Matrix.fromBlocks A 0 0 D

/-- Exactly the two conditional physical jumps in DRE20 equation (7), in sector order. -/
def conditionalJumps (lPlus lMinus : BulkOp) : Bool → SpinOp
  | true => sectorDiagonal lPlus 0
  | false => sectorDiagonal 0 lMinus

/-- The off-diagonal block in DRE20 (14), before the fixed normalization Λ. -/
noncomputable def flipBlock (A B : BulkOp) : BulkOp :=
  (1 / 2 : ℂ) • (1 + A * B⁻¹)

/-- The literal weak bridge F(0), in bulk⊕bulk sector coordinates. -/
noncomputable def rawBridge (A B : BulkOp) : SpinOp :=
  Matrix.fromBlocks 0 (flipBlock A B) (flipBlock B A) 0

/-- A fixed nonzero real normalization; the source sets r=1/Λ. -/
noncomputable def bridge (A B : BulkOp) (r : ℝ) : SpinOp :=
  (r : ℂ) • rawBridge A B

/-- In this sector one Hermitian completion supplies both the Sylvester
relation and scalarity of the one-jump fixed algebra. -/
def SectorI16Package (A l : BulkOp) : Prop :=
  ∃ B : BulkOp, B.IsHermitian ∧
    (B * A + A * B =
      (Complex.I / 2) • ((lᴴ * l) * A - A * (lᴴ * l))) ∧
    ∀ X : BulkOp,
      generatorAdjoint B (fun _ : Unit ↦ l) X = 0 →
        ∃ z : ℂ, X = z • (1 : BulkOp)

variable [Nonempty b]

/-- Positive sector matrices with modular jumps, I16 completions, plus-sector
CAR and nonzero bridge amplitude admit a conditional base and a completed
weak bridge. The strict-KMS Dirichlet sum has scalar kernel and a positive
Rayleigh gap at this fixed dimension. -/
theorem exists_base_bridge_scalar_kernel_and_gap_of_sector_i16
    {A B lPlus lMinus : BulkOp}
    (hA : A.PosDef) (hB : B.PosDef)
    (hModPlus : A * lPlusᴴ = lPlus * A)
    (hModMinus : B * lMinusᴴ = lMinus * B)
    (hI16Plus : SectorI16Package A lPlus)
    (hI16Minus : SectorI16Package B lMinus)
    {r : ℝ} (hr : r ≠ 0)
    (hCAR : lPlus * lPlusᴴ + lPlusᴴ * lPlus =
      (2 : ℂ) • (1 : BulkOp)) :
    ∃ BPlus BMinus : BulkOp,
      BPlus.IsHermitian ∧ BMinus.IsHermitian ∧
      ∃ C : SpinOp, C.IsHermitian ∧
        (C * sectorDiagonal A B + sectorDiagonal A B * C =
          (Complex.I / 2) •
            (jumpIntensity (fun _ : Unit ↦ bridge A B r) * sectorDiagonal A B -
             sectorDiagonal A B * jumpIntensity (fun _ : Unit ↦ bridge A B r))) ∧
        (∀ X : SpinOp,
          (kmsDirichletCoordinate (sectorDiagonal A B)
              (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus) +
            kmsDirichletCoordinate (sectorDiagonal A B) C
              (fun _ : Unit ↦ bridge A B r)) *ᵥ
              (CFC.sqrt (kmsCoordinateMetric (sectorDiagonal A B)) *ᵥ Matrix.vec X) = 0 →
          ∃ z : ℂ, X = z • (1 : SpinOp)) ∧
        ∃ g : ℝ, 0 < g ∧ ∀ v : EuclideanSpace ℂ ((b ⊕ b) × (b ⊕ b)),
          ‖v‖ = 1 →
          star (CFC.sqrt (kmsCoordinateMetric (sectorDiagonal A B)) *ᵥ
            Matrix.vec (1 : SpinOp)) ⬝ᵥ (EuclideanSpace.equiv _ ℂ v) = 0 →
          g ≤ (star (EuclideanSpace.equiv _ ℂ v) ⬝ᵥ
            ((kmsDirichletCoordinate (sectorDiagonal A B)
                (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus) +
              kmsDirichletCoordinate (sectorDiagonal A B) C
                (fun _ : Unit ↦ bridge A B r)) *ᵥ (EuclideanSpace.equiv _ ℂ v))).re := by
  exact C113.WeakBridge.exists_base_bridge_scalar_kernel_and_gap_of_sector_i16
    hA hB hModPlus hModMinus hI16Plus hI16Minus hr hCAR

end Sectors

end C113Pilot
end
