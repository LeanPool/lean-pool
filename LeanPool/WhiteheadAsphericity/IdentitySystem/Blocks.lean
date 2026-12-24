/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Path

/-! Block sums with repetitions and empty index types, allowing genuine coupling. -/
@[expose] public section

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]


open Matrix

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Every occurrence selects a row, with multiplicity allowed. -/
def blocksLinear (K : ι → Type) (row : A → ι) :
    Inputs K →ₗ[ℝ] Mat (Σ a, K (row a)) where
  toFun X := blockDiagonal' (fun a => X (row a))
  map_add' X Z := blockDiagonal'_add (fun a => X (row a)) (fun a => Z (row a))
  map_smul' c X := blockDiagonal'_smul c (fun a => X (row a))

/-- Build the block diagonal unitary whose blocks are the input matrices selected by the row. -/
def repeatBlocks (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (row : A → ι) : UMap (Inputs K) (Mat (Σ a, K (row a))) where
  toFun := blocksLinear K row
  smooth := (blocksLinear K row).toContinuousLinearMap.contDiff
  unitary X := by
    have h₁ : (fun a => star (X.val (row a)) * X.val (row a)) =
        (1 : ∀ a, Mat (K (row a))) := funext (fun a => (eval_unitary X (row a)).1)
    have h₂ : (fun a => X.val (row a) * star (X.val (row a))) =
        (1 : ∀ a, Mat (K (row a))) := funext (fun a => (eval_unitary X (row a)).2)
    change blockDiagonal' (fun a => X.val (row a)) ∈ unitary _
    constructor
    · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
      exact (congrArg blockDiagonal' h₁).trans blockDiagonal'_one
    · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
      exact (congrArg blockDiagonal' h₂).trans blockDiagonal'_one

end IdentitySystem.Fixed
