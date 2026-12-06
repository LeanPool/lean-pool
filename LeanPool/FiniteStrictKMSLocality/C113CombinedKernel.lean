/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113I16SectorScalars
public import LeanPool.FiniteStrictKMSLocality.C113GeneralSylvester

/-! DRE20 BR12: first joint fixed-kernel bridge for the conditional base and the
modular weak control jump. The DRE16 sector primitivity remains an explicit input. -/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C113.WeakBridge
open C113.ConditionalSectors
variable {b : Type*} [Fintype b] [DecidableEq b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

omit [Fintype b] in
private lemma scalar_diagonal_eq_scalar_add_projection (zPlus zMinus : ℂ) :
    sectorDiagonal (zPlus • (1 : BulkOp)) (zMinus • (1 : BulkOp)) =
      zMinus • (1 : SpinOp) + (zPlus-zMinus) • plusProjection := by
  have hone : (1 : SpinOp) = sectorDiagonal 1 1 := Matrix.fromBlocks_one.symm
  rw [hone]
  simp only [plusProjection, sectorDiagonal_smul, sectorDiagonal_sub, sectorDiagonal_add,
    smul_zero, sub_smul]
  congr 1 <;> abel

/-- An actual nonzero modular bridge cannot commute with unequal sector scalars. -/
theorem scalar_sector_bridge_commutation [Nonempty b] {A B : BulkOp}
    (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : r ≠ 0)
    {zPlus zMinus : ℂ}
    (hcomm : bridge A B r *
        sectorDiagonal (zPlus • (1 : BulkOp)) (zMinus • (1 : BulkOp)) =
      sectorDiagonal (zPlus • (1 : BulkOp)) (zMinus • (1 : BulkOp)) * bridge A B r) :
    zPlus = zMinus := by
  have hform := scalar_diagonal_eq_scalar_add_projection (b := b) zPlus zMinus
  rw [hform] at hcomm
  have hzero : (zPlus-zMinus) •
      (bridge A B r * plusProjection - plusProjection * bridge A B r) = 0 := by
    calc
      _ = bridge A B r * (zMinus • (1 : SpinOp) +
            (zPlus-zMinus) • plusProjection) -
          (zMinus • (1 : SpinOp) + (zPlus-zMinus) • plusProjection) * bridge A B r := by
            simp only [smul_sub, Matrix.mul_add, add_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
            abel
      _ = 0 := sub_eq_zero.mpr hcomm
  by_contra hne
  have hcoeff : zPlus-zMinus ≠ 0 := sub_ne_zero.mpr hne
  have hz := (smul_eq_zero.mp hzero).resolve_left hcoeff
  exact bridge_does_not_commute hA hB hr hz

/-- If a sector-primitive base and a faithful modular weak bridge both fix an
observable, it is scalar. This is the actual intersection of the two fixed
kernels; it does not yet identify the fixed kernel of the summed generator. -/
theorem joint_base_bridge_fixed_scalar [Nonempty b]
    {BPlus BMinus lPlus lMinus A B : BulkOp}
    (hBPlus : BPlus.IsHermitian) (hBMinus : BMinus.IsHermitian)
    {ρBase ρBridge : SpinOp} (hρBase : ρBase.PosDef)
    (hstatBase : C113.generator (sectorDiagonal BPlus BMinus)
      (conditionalJumps lPlus lMinus) ρBase = 0)
    (hCAR : lPlus * lPlusᴴ + lPlusᴴ * lPlus = (2 : ℂ) • (1 : BulkOp))
    (hI16Plus : ∀ X : BulkOp,
      C113.generatorAdjoint BPlus (fun _ : Unit ↦ lPlus) X = 0 →
        ∃ z : ℂ, X = z • (1 : BulkOp))
    (hI16Minus : ∀ X : BulkOp,
      C113.generatorAdjoint BMinus (fun _ : Unit ↦ lMinus) X = 0 →
        ∃ z : ℂ, X = z • (1 : BulkOp))
    (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : r ≠ 0)
    {C : SpinOp} (hC : C.IsHermitian) (hρBridge : ρBridge.PosDef)
    (hstatBridge : C113.generator C (fun _ : Unit ↦ bridge A B r) ρBridge = 0)
    (X : SpinOp)
    (hbase : C113.generatorAdjoint (sectorDiagonal BPlus BMinus)
      (conditionalJumps lPlus lMinus) X = 0)
    (hbridge : C113.generatorAdjoint C (fun _ : Unit ↦ bridge A B r) X = 0) :
    ∃ z : ℂ, X = z • (1 : SpinOp) := by
  obtain ⟨zPlus,zMinus,hX⟩ :=
    (fixed_base_iff_two_sector_scalars hBPlus hBMinus lPlus lMinus
      hρBase hstatBase hCAR hI16Plus hI16Minus X).mp hbase
  have hc := (C113.generatorAdjoint_fixed_iff_commutes hC
    (fun _ : Unit ↦ bridge A B r) hρBridge hstatBridge X).mp hbridge
  have hcomm : bridge A B r * X = X * bridge A B r := hc.2.1 ()
  rw [hX] at hcomm
  have heq := scalar_sector_bridge_commutation hA hB hr hcomm
  refine ⟨zPlus, ?_⟩
  rw [hX, ← heq]
  have hone : (1 : SpinOp) = sectorDiagonal 1 1 := Matrix.fromBlocks_one.symm
  rw [hone]
  simp only [sectorDiagonal_smul]

/-- Source-faithful constructed weak bridge with exact joint fixed kernel. The
same positive modular matrix supplies the faithful state for both generators;
conditional sector primitivity and base stationarity remain explicit DRE16
inputs. The positive bridge energy is also retained. -/
theorem exists_completed_bridge_joint_fixed_scalar [Nonempty b]
    {BPlus BMinus lPlus lMinus A B : BulkOp}
    (hBPlus : BPlus.IsHermitian) (hBMinus : BMinus.IsHermitian)
    (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : r ≠ 0)
    (hstatBase : C113.generator (sectorDiagonal BPlus BMinus)
      (conditionalJumps lPlus lMinus)
      (sectorDiagonal A B * sectorDiagonal A B) = 0)
    (hCAR : lPlus * lPlusᴴ + lPlusᴴ * lPlus = (2 : ℂ) • (1 : BulkOp))
    (hI16Plus : ∀ X : BulkOp,
      C113.generatorAdjoint BPlus (fun _ : Unit ↦ lPlus) X = 0 →
        ∃ z : ℂ, X = z • (1 : BulkOp))
    (hI16Minus : ∀ X : BulkOp,
      C113.generatorAdjoint BMinus (fun _ : Unit ↦ lMinus) X = 0 →
        ∃ z : ℂ, X = z • (1 : BulkOp)) :
    ∃ C : SpinOp, C.IsHermitian ∧
      (∀ X, C113.generator C (fun _ : Unit ↦ bridge A B r)
        (C113.gamma (sectorDiagonal A B) X) =
        C113.gamma (sectorDiagonal A B)
          (C113.generatorAdjoint C (fun _ : Unit ↦ bridge A B r) X)) ∧
      C113.generator C (fun _ : Unit ↦ bridge A B r)
        (sectorDiagonal A B * sectorDiagonal A B) = 0 ∧
      0 < -Matrix.trace (sectorDiagonal A B * plusProjectionᴴ *
        sectorDiagonal A B * C113.generatorAdjoint C
          (fun _ : Unit ↦ bridge A B r) plusProjection) ∧
      (∀ X : SpinOp,
        C113.generatorAdjoint (sectorDiagonal BPlus BMinus)
          (conditionalJumps lPlus lMinus) X = 0 →
        C113.generatorAdjoint C (fun _ : Unit ↦ bridge A B r) X = 0 →
          ∃ z : ℂ, X = z • (1 : SpinOp)) := by
  obtain ⟨C,hC,hK,hS,hE⟩ := exists_completed_bridge_kms_energy_pos hA hB hr
  let M : SpinOp := sectorDiagonal A B
  have hM : M.PosDef := sectorDiagonal_posDef hA hB
  have hρ : (M * M).PosDef := by
    simpa only [hM.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self M hM.mulVec_injective
  refine ⟨C,hC,hK,hS,hE,?_⟩
  intro X hbase hbridge
  exact joint_base_bridge_fixed_scalar hBPlus hBMinus hρ hstatBase hCAR
    hI16Plus hI16Minus hA hB hr hC hρ hS X hbase hbridge

end C113.WeakBridge
