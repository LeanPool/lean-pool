/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order

/-! Finite rectangular isometric inverse compression and its shifted resolvent form. -/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace C126ResolventCompression

variable {J K : Type*} [Fintype J] [Fintype K]
  [DecidableEq J] [DecidableEq K]

omit [DecidableEq K] in
/-- A rectangular matrix with orthonormal columns acts injectively on vectors. -/
lemma isometry_mulVec_injective
    (V : Matrix K J ℂ) (hV : Vᴴ * V = 1) :
    Function.Injective V.mulVec := by
  intro x y hxy
  calc
    x = (Vᴴ * V) *ᵥ x := by simp [hV]
    _ = Vᴴ *ᵥ (V *ᵥ x) := (Matrix.mulVec_mulVec x Vᴴ V).symm
    _ = Vᴴ *ᵥ (V *ᵥ y) := by rw [hxy]
    _ = (Vᴴ * V) *ᵥ y := Matrix.mulVec_mulVec y Vᴴ V
    _ = y := by simp [hV]

/-- Finite rectangular isometric inverse compression.  The proof uses
`Matrix.PosDef.fromBlocks₁₁` twice: first for the positive block
`[[X,1],[1,X⁻¹]]`, then after isometric block compression. -/
theorem inverse_compression_le
    (X : Matrix K K ℂ) (V : Matrix K J ℂ)
    (hX : X.PosDef) (hV : Vᴴ * V = 1) :
    (Vᴴ * X * V)⁻¹ ≤ Vᴴ * X⁻¹ * V := by
  let : Invertible X := hX.isUnit.invertible
  have hXblock :
      (Matrix.fromBlocks X (1 : Matrix K K ℂ)
        (1 : Matrix K K ℂ) X⁻¹).PosSemidef := by
    have hSchur :
        (X⁻¹ - (1 : Matrix K K ℂ)ᴴ * X⁻¹ * 1).PosSemidef := by
      simpa using (Matrix.PosSemidef.zero : (0 : Matrix K K ℂ).PosSemidef)
    have h := (Matrix.PosDef.fromBlocks₁₁
      (A := X) (B := (1 : Matrix K K ℂ)) (D := X⁻¹) hX).2 hSchur
    simpa using h
  let W : Matrix (K ⊕ K) (J ⊕ J) ℂ := Matrix.fromBlocks V 0 0 V
  have hcompressed := hXblock.conjTranspose_mul_mul_same W
  have hblock_eq :
      Wᴴ * (Matrix.fromBlocks X (1 : Matrix K K ℂ)
        (1 : Matrix K K ℂ) X⁻¹) * W =
      Matrix.fromBlocks (Vᴴ * X * V) (1 : Matrix J J ℂ)
        (1 : Matrix J J ℂ) (Vᴴ * X⁻¹ * V) := by
    simp [W, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.mul_assoc, hV]
  have hJblock :
      (Matrix.fromBlocks (Vᴴ * X * V) (1 : Matrix J J ℂ)
        (1 : Matrix J J ℂ) (Vᴴ * X⁻¹ * V)).PosSemidef := by
    simpa only [hblock_eq] using hcompressed
  have hB : (Vᴴ * X * V).PosDef :=
    hX.conjTranspose_mul_mul_same (isometry_mulVec_injective V hV)
  let : Invertible (Vᴴ * X * V) := hB.isUnit.invertible
  have hJblock' :
      (Matrix.fromBlocks (Vᴴ * X * V) (1 : Matrix J J ℂ)
        (1 : Matrix J J ℂ)ᴴ (Vᴴ * X⁻¹ * V)).PosSemidef := by
    simpa using hJblock
  have hSchur := (Matrix.PosDef.fromBlocks₁₁
    (A := Vᴴ * X * V) (B := (1 : Matrix J J ℂ))
    (D := Vᴴ * X⁻¹ * V) hB).1 hJblock'
  exact Matrix.le_iff.mpr (by simpa using hSchur)

/-- The shifted form needed for the scalar resolvent integral. -/
theorem shifted_inverse_compression_le
    (M : Matrix K K ℂ) (V : Matrix K J ℂ) (t : ℝ)
    (hM : M.PosDef) (ht : 0 ≤ t) (hV : Vᴴ * V = 1) :
    (Vᴴ * (M + t • (1 : Matrix K K ℂ)) * V)⁻¹ ≤
      Vᴴ * (M + t • (1 : Matrix K K ℂ))⁻¹ * V := by
  have htI : (t • (1 : Matrix K K ℂ)).PosSemidef :=
    Matrix.PosSemidef.smul Matrix.PosSemidef.one ht
  exact inverse_compression_le (M + t • (1 : Matrix K K ℂ)) V
    (hM.add_posSemidef htI) hV


end C126ResolventCompression
