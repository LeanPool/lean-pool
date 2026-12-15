/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ConditionalBase

/-! DRE20 BR12 §3, §5: carry the *same* retained I16 sector completions
through the actual two-sector base and constructed weak bridge. The sector
sampler and primitive fixed-algebra premises remain physical inputs. -/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113.WeakBridge
open C113.ConditionalSectors
variable {b : Type*} [Fintype b] [DecidableEq b] [Nonempty b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

/-- Retained I16 data for one conditional sector. The Sylvester and scalarity
claims refer to the *same* Hermitian completion. This is the exact input
package the source uses for its canonical bulk generator; it is not proved
for a physical Ising sampler here. -/
def SectorI16Package (A l : BulkOp) : Prop :=
  ∃ B : BulkOp, B.IsHermitian ∧
    (B * A + A * B =
      (Complex.I / 2) • ((lᴴ * l) * A - A * (lᴴ * l))) ∧
    ∀ X : BulkOp,
      C113.generatorAdjoint B (fun _ : Unit ↦ l) X = 0 →
        ∃ z : ℂ, X = z • (1 : BulkOp)

/-- Sectorwise modular and retained I16 data construct the actual global
conditional base and weak bridge, with scalar strict-KMS sum kernel and a
positive finite-dimensional Euclidean gap. The result does not claim an
Ising realization, quantitative or chain-uniform gap, or mixing rate. -/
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
            (C113.jumpIntensity (fun _ : Unit ↦ bridge A B r) * sectorDiagonal A B -
             sectorDiagonal A B * C113.jumpIntensity (fun _ : Unit ↦ bridge A B r))) ∧
        (∀ X : SpinOp,
          (C113.kmsDirichletCoordinate (sectorDiagonal A B)
              (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus) +
            C113.kmsDirichletCoordinate (sectorDiagonal A B) C
              (fun _ : Unit ↦ bridge A B r)) *ᵥ
              (CFC.sqrt (C113.kmsCoordinateMetric (sectorDiagonal A B)) *ᵥ Matrix.vec X) = 0 →
          ∃ z : ℂ, X = z • (1 : SpinOp)) ∧
        ∃ g : ℝ, 0 < g ∧ ∀ v : EuclideanSpace ℂ ((b ⊕ b) × (b ⊕ b)),
          ‖v‖ = 1 →
          star (CFC.sqrt (C113.kmsCoordinateMetric (sectorDiagonal A B)) *ᵥ
            Matrix.vec (1 : SpinOp)) ⬝ᵥ (EuclideanSpace.equiv _ ℂ v) = 0 →
          g ≤ (star (EuclideanSpace.equiv _ ℂ v) ⬝ᵥ
            ((C113.kmsDirichletCoordinate (sectorDiagonal A B)
                (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus) +
              C113.kmsDirichletCoordinate (sectorDiagonal A B) C
                (fun _ : Unit ↦ bridge A B r)) *ᵥ (EuclideanSpace.equiv _ ℂ v))).re := by
  obtain ⟨BPlus, hBPlus, hSylPlus, hScalarPlus⟩ := hI16Plus
  obtain ⟨BMinus, hBMinus, hSylMinus, hScalarMinus⟩ := hI16Minus
  have hModBase := conditionalJumps_modular_of_bulk hModPlus hModMinus
  have hSylBase := conditional_base_sylvester_of_bulk hSylPlus hSylMinus
  obtain ⟨C, hC, hSylBridge, g, hg, hgap⟩ :=
    exists_completed_bridge_with_conditional_kms_euclidean_unit_gap
      hBPlus hBMinus hA hB hr hCAR hScalarPlus hScalarMinus hModBase hSylBase
  refine ⟨BPlus, BMinus, hBPlus, hBMinus, C, hC, hSylBridge, ?_, g, hg, hgap⟩
  intro X hKernel
  exact base_bridge_kms_sum_kernel_scalar
    hBPlus hBMinus hA hB hr hCAR hScalarPlus hScalarMinus hModBase hSylBase
    hC hSylBridge X hKernel

end C113.WeakBridge
