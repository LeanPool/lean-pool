/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Native

/-! # A central character visible in a terminal niltest -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Terminal
open Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The central action is nontrivial on the observable. No chosen
presentation of the character is required in subsequent steps. -/
def VerticalTest {s d : ℕ} {G : Geometry s d} (T : Nil G) : Prop :=
  ∃ z : G.model.RealGroup,
    z.coord ∈ (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ ∧
    (∀ x, Commute z x) ∧ ∃ c : ℂ, c ≠ 1 ∧
      ∀ x, T.observable (z • x) = c * T.observable x

end Chowla.Terminal
