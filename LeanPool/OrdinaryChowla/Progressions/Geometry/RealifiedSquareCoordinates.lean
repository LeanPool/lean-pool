/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import LeanPool.OrdinaryChowla.Progressions.Linear.SquareBasisGeometry

/-! # Realified Square Coordinates -/

@[expose] public section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

/-- Identify the realified square subalgebra with the square of the realified filtration. -/
noncomputable def realifiedSquareEquiv :
    (ℝ ⊗[ℚ] F.squareLieSubalgebra) ≃ₗ[ℚ] F.realification.squareLieSubalgebra :=
  let e := ((F.squareCoordinates.baseChange ℚ ℝ _ _).trans
    (TensorProduct.prodRight ℚ ℝ ℝ L (F.layer 2))).trans
      ((LinearEquiv.refl ℝ (ℝ ⊗[ℚ] L)).prodCongr (realificationSubmoduleEquiv (F.layer 2)))
  (e.restrictScalars ℚ).trans F.realification.squareCoordinates.symm

theorem realifiedSquareEquiv_tmul (r : ℝ) (x : F.squareLieSubalgebra) :
    (F.realifiedSquareEquiv (r ⊗ₜ[ℚ] x)).val =
      (r ⊗ₜ[ℚ] x.val.1, r ⊗ₜ[ℚ] x.val.2) := by
  apply Prod.ext
  · change r ⊗ₜ[ℚ] x.val.2 + r ⊗ₜ[ℚ] (x.val.1 - x.val.2) = r ⊗ₜ[ℚ] x.val.1
    rw [← TensorProduct.tmul_add]
    congr 1
    abel
  · rfl

theorem realifiedSquareEquiv_fst (x : ℝ ⊗[ℚ] F.squareLieSubalgebra) :
    F.realification.squareFst (F.realifiedSquareEquiv x) = realificationLieHom F.squareFst x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => exact congrArg Prod.fst (F.realifiedSquareEquiv_tmul r x)
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realifiedSquareEquiv_snd (x : ℝ ⊗[ℚ] F.squareLieSubalgebra) :
    F.realification.squareSnd (F.realifiedSquareEquiv x) = realificationLieHom F.squareSnd x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => exact congrArg Prod.snd (F.realifiedSquareEquiv_tmul r x)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Lie algebra equivalence over `ℚ` induced by `realifiedSquareEquiv`. -/
noncomputable def realifiedSquareLieEquiv :
    (ℝ ⊗[ℚ] F.squareLieSubalgebra) ≃ₗ⁅ℚ⁆ F.realification.squareLieSubalgebra where
  toFun := F.realifiedSquareEquiv
  invFun := F.realifiedSquareEquiv.symm
  left_inv := F.realifiedSquareEquiv.left_inv
  right_inv := F.realifiedSquareEquiv.right_inv
  map_add' := F.realifiedSquareEquiv.map_add
  map_smul' := F.realifiedSquareEquiv.map_smul
  map_lie' := by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · change F.realification.squareFst (F.realifiedSquareEquiv ⁅x, y⁆) =
        F.realification.squareFst ⁅F.realifiedSquareEquiv x, F.realifiedSquareEquiv y⁆
      simp only [realifiedSquareEquiv_fst, LieHom.map_lie]
    · change F.realification.squareSnd (F.realifiedSquareEquiv ⁅x, y⁆) =
        F.realification.squareSnd ⁅F.realifiedSquareEquiv x, F.realifiedSquareEquiv y⁆
      simp only [realifiedSquareEquiv_snd, LieHom.map_lie]

end Erdos3.NilpotentLieFiltration

end

end OAI
