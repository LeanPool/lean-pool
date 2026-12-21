/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Vertical.Test
public import LeanPool.OrdinaryChowla.Abelian.Test

/-! # The three outcomes of vertical frequency extraction -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The original model is retained in the third branch. The smaller
model in the second branch is common to all retained locations. -/
def Reduction (s C : ℕ) : Prop :=
  ∀ {d : ℕ} {G : Geometry s d} {D : Scene} {p : ℝ},
    1 ≤ p → 0 < D.h → 0 < D.Y → G.model.GeometryComplexityLE p →
    D.Many (exp p) (NativeTest G D.h p) →
    let q := (p + C) ^ C
    D.Many (exp q) (fun u f => ∃ P, Chowla.Abelian.Test s D.h u (exp q) P f) ∨
    (∃ n < d, ∃ E : Geometry s n, E.model.GeometryComplexityLE q ∧
      D.Many (exp q) (NativeTest E D.h q)) ∨
    (¬(∀ x y : G.L, ⁅x, y⁆ = 0) ∧ Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Terminal.VerticalTest t))

end Chowla.Vertical
