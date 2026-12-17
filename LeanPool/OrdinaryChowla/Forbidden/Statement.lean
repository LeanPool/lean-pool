/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Forbidden.Native
public import LeanPool.OrdinaryChowla.Pair.Statement

/-! # The single-edge obstruction required by the terminal descent -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair MarkedGraph
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- A horizontal character annihilating the middle factor of a projected
comparison approximates the corresponding orbit throughout its cofactor window. -/
def AlignedBound (s C : ℕ) : Prop :=
  ∀ {d : ℕ} {G : Geometry s d} {u h b q : ℕ} {Q p : ℝ}
    {i : Bool} {T : Nil G} {χ : G.L →ₗ[ℚ] ℚ}
    {K : LieSubalgebra ℚ (Bool → G.L)} {g : JointPath G},
    0 ≤ p → (d : ℝ) ≤ p → 0 < Q → Q ≤ (q : ℝ) → 0 < h →
    u ≤ q * b → q * b < u + h → Subdirect.Horizontal χ →
    (∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (p + 2) ^ 30) →
    (∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0) →
    Split (square G) g K (width h Q) p → Aligned G g i b q T →
    Cofactor s (orbit χ T) u h (exp ((p + C) ^ C)) Q q

end Chowla.Forbidden
