/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Pair
public import LeanPool.OrdinaryChowla.MarkedGraph.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Automorphism comparisons for the retained edges -/

@[expose] public section
noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

/-- A comparison where the middle subgroup identifies the two
projections through one rational Lie automorphism. -/
def Linked (G : Geometry s d) (h u v p q : ℕ) (A T : Nil G) (H r : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q * b ∧ q * b < u + h ∧ v ≤ p * b ∧ p * b < v + h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (g : JointPath G),
      Split (square G) g K H r ∧ Aligned G g false b q A ∧ Aligned G g true b p T ∧
      ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r + 2) ^ 8) ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (r + 2) ^ 8)

/-- Every labelled graph edge carries the stated comparison between its endpoint tests. -/
def Links {ι : Type*} (D : Scene) (G : Geometry s d)
    (z : ι → ℕ) (T : ι → Nil G) (E : Lift.Edges ι) (l : ℕ) : Prop :=
  ∀ ⦃i n p q⦄, (p, q) ∈ E i n →
    Linked G D.h (z i) (z n) p q (T i) (T n) (MarkedGraph.width D.h D.Q)
      (log (rate D.x l))

end Chowla.Terminal
