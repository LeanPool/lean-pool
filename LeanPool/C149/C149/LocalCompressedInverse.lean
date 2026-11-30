/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalPlaneFrame

/-! Inverse of a reducing positive helper on the actual
two-column plane, without assuming a local inverse formula. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43LocalCompressedInverse
open C149.DRE43LocalPlaneFrame
open C149.HelperPlaneRank C149.HelperPlaneInvariance
open C149.TwoEigenvalueGeometricWrapper
open C149.ProjectionPlaneInterface
open C149.PhysicalHS

variable {k j : Type*} [Fintype k] [DecidableEq k]
  [Fintype j] [DecidableEq j]

theorem compressed_inverse_of_reducing (B : Matrix k k ℂ)
    (V : Matrix k j ℂ) (hV : Vᴴ * V = 1)
    (hB : IsUnit B) (hComm : B * (V * Vᴴ) = (V * Vᴴ) * B) :
    (Vᴴ*B*V)⁻¹=Vᴴ*B⁻¹*V := by
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hEB : B*(V*Vᴴ)*B⁻¹=V*Vᴴ := by
    calc
      B*(V*Vᴴ)*B⁻¹ = ((V*Vᴴ)*B)*B⁻¹ := by rw [hComm]
      _ = V*Vᴴ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBd,
        Matrix.mul_one]
  apply Matrix.inv_eq_right_inv
  calc
    (Vᴴ*B*V)*(Vᴴ*B⁻¹*V) = Vᴴ*(B*(V*Vᴴ)*B⁻¹)*V := by
      simp only [Matrix.mul_assoc]
    _ = Vᴴ*(V*Vᴴ)*V := by rw [hEB]
    _ = 1 := by simp only [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

theorem actual_plane_inverse_root {N : ℕ}
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (hN : 0 < N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (d : PairedNormalForm P) (i : Fin N) :
    (planeFrame d i)ᴴ *
      (fixedHelperRoot (repeatedHelper N p q))⁻¹ * planeFrame d i =
      (rootMatC N p q)⁻¹ := by
  let B := fixedHelperRoot (repeatedHelper N p q)
  have hTau := repeatedHelper_posDef N hN p q hp hq
  have hB : IsUnit B := (fixedHelperRoot_posDef hTau).isUnit
  have hComm : B*(planeFrame d i*(planeFrame d i)ᴴ)=
      (planeFrame d i*(planeFrame d i)ᴴ)*B := by
    rw [planeFrame_projection]
    exact actualRoot_commutes_plane d p q hp.le hq.le i
  have hh := compressed_inverse_of_reducing B (planeFrame d i)
    (planeFrame_gram d i) hB hComm
  dsimp [B] at hh
  rw [actualRoot_eq N p q hp.le hq.le, planeFrame_root d i p q] at hh
  rw [actualRoot_eq N p q hp.le hq.le]
  exact hh.symm

end C149.DRE43LocalCompressedInverse
