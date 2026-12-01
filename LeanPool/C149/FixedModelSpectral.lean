/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41CappedOutputOrder
public import LeanPool.C149.C003B.QuantumEntropy
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! Exponential and fixed spectral descriptions of the diagonal model. -/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace C149.DRE41.ModelYJoin

variable {H J : Type*} [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J]

/-- The literal fixed diagonal model is the exponential of its fixed real
Hermitian generator, including every unused ordinary complement direction. -/
theorem diagonalModel_eq_exp (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (γ : J → ℝ) (T : ℝ) :
    C149.DRE41.InputSandwich.diagonalModel U
      (Matrix.diagonal fun j => (Real.exp (-T*γ j) : ℂ)) =
    NormedSpace.exp ((-T) • C149.DRE41.InputLog.rawExponent U γ) := by
  let D := C149.DRE41.InputSandwich.diagonalModel U
    (Matrix.diagonal fun j => (Real.exp (-T*γ j) : ℂ))
  have hD : D.PosDef := C149.DRE41.InputLog.diagonalModel_posDef U hU _
    (fun j => Real.exp_pos _)
  have hlog : CFC.log D = (-T) • C149.DRE41.InputLog.rawExponent U γ := by
    simpa only [D] using C149.DRE41.InputLog.log_exponentialModel U hU γ T
  change D = _
  calc
    D = NormedSpace.exp (CFC.log D) :=
      (CFC.exp_log D hD.isStrictlyPositive).symm
    _ = _ := by rw [hlog]

/-- One unitary spectral frame, chosen from the fixed Hermitian generator,
works at every time.  The eigenvalue list includes inactive zero directions. -/
theorem diagonalModel_fixed_spectral (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (γ : J → ℝ) (T : ℝ) :
    let G := C149.DRE41.InputLog.rawExponent U γ
    let hG : G.IsHermitian :=
      isHermitian_mul_mul_conjTranspose U
        (C003B.QuantumEntropy.realDiagonal_isHermitian γ)
    C149.DRE41.InputSandwich.diagonalModel U
      (Matrix.diagonal fun j => (Real.exp (-T*γ j) : ℂ)) =
    C003B.QuantumEntropy.spectralState hG.eigenvectorUnitary
      (fun i => Real.exp (-T * hG.eigenvalues i)) := by
  dsimp only
  let G := C149.DRE41.InputLog.rawExponent U γ
  have hG : G.IsHermitian :=
    isHermitian_mul_mul_conjTranspose U
      (C003B.QuantumEntropy.realDiagonal_isHermitian γ)
  have hs : ((-T) • G).IsHermitian := hG.smul (by simp [IsSelfAdjoint])
  calc
    _ = NormedSpace.exp ((-T) • G) := diagonalModel_eq_exp U hU γ T
    _ = cfc Real.exp ((-T) • G) :=
      (CFC.real_exp_eq_normedSpace_exp hs.isSelfAdjoint).symm
    _ = cfc (fun x : ℝ => Real.exp (-T * x)) G := by
      simpa only [smul_eq_mul] using
        (cfc_comp_smul (-T) Real.exp G (ha := hG.isSelfAdjoint)).symm
    _ = C003B.QuantumEntropy.spectralState hG.eigenvectorUnitary
          (fun i => Real.exp (-T * hG.eigenvalues i)) := by
      rw [hG.cfc_eq]
      rfl

end C149.DRE41.ModelYJoin
