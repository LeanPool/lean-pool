/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Through
public import LeanPool.OrdinaryChowla.StepDrop.Transport
public import LeanPool.OrdinaryChowla.StepDrop.Section
public import LeanPool.OrdinaryChowla.StepDrop.Outer

/-! # A rational subgroup model for the middle of a biased nilsequence -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- The output of graded refiltration, before freezing the outer
factors and taking a quotient. The final constant is kept separate
so lattice normalization is allowed in the factorization. -/
structure Refilter (T : D.Niltest wt) (H p : ℝ) where
  /-- Lie algebra of the intermediate model used to change the filtration. -/
  M : Type u
  /-- Lie bracket on the intermediate algebra. -/
  [ring : LieRing M]
  /-- Rational scalar structure of the intermediate Lie algebra. -/
  [alg : LieAlgebra ℚ M]
  /-- Dimension of the intermediate model. -/
  e : ℕ
  /-- Filtered nilmanifold on which the middle factor is represented. -/
  E : RationalFilteredNilmanifold M (s + 1) e
  cost : E.GeometryComplexityLE p
  /-- Filtered map of the intermediate algebra to the original algebra. -/
  φ : M →ₗ⁅ℚ⁆ L
  filtered : Filtered E.filtration D.filtration φ.toLinearMap
  inj : Function.Injective (realificationLieHom φ)
  embedding : MatrixBound E D φ.toLinearMap p
  invariant : ∀ z ∈ E.filtration.realification.subgroup (s + 1), ∀ x : D.Space,
    T.observable (groupMap D E.filtration φ z • x) = T.observable x
  /-- Polynomial trajectory before applying the filtered map. -/
  Y : PolyGroup E.filtration.realification
  /-- Left outer polynomial factor. -/
  X : PolyGroup D.filtration.realification
  /-- Right outer polynomial factor. -/
  Z : PolyGroup D.filtration.realification
  /-- Constant group element correcting the right factor. -/
  κ : D.RealGroup
  lattice : κ ∈ D.realLattice
  outer : Outer D H p X Z
  exactness : X * push E.filtration D.filtration φ filtered Y * Z *
    D.filtration.realification.adaptedConstantGroupHom wt κ = traj D T

end Chowla.StepDrop
