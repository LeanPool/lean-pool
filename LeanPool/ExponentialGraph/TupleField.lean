/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.Definitions
import Mathlib.Algebra.AlgebraicCard

/-! # The number field of an algebraic tuple and its elementary properties -/

@[expose] public section

namespace ExponentialGraph

open IntermediateField

instance {n : ℕ} (γ : AlgebraicTuple n) : NumberField (tupleField γ) where
  to_charZero := inferInstance
  to_finiteDimensional := by
    unfold tupleField
    apply finiteDimensional_adjoin
    rintro _ ⟨j, rfl⟩
    exact (γ j).property

/-- Each coordinate, as an element of the joint number field. -/
noncomputable def coordinate {n : ℕ} (γ : AlgebraicTuple n) (j : Vars n) : tupleField γ :=
  ⟨γ j, subset_adjoin ℚ _ (Set.mem_range_self j)⟩

@[simp] theorem coordinate_val {n : ℕ} (γ : AlgebraicTuple n) (j : Vars n) :
    ((coordinate γ j : tupleField γ) : ℂ) = (γ j : ℂ) := rfl

@[simp] theorem tupleDegree_pos {n : ℕ} (γ : AlgebraicTuple n) : 0 < tupleDegree γ := by
  change 0 < Module.finrank ℚ (tupleField γ)
  exact Module.finrank_pos

/-- Algebraic tuples in the fixed complex embedding form a countable type. -/
theorem algebraicTuple_countable (n : ℕ) : Countable (AlgebraicTuple n) := by
  have hs : Set.Countable {z : ℂ | IsIntegral ℚ z} := by
    simpa only [isAlgebraic_iff_isIntegral] using (Algebraic.countable ℚ ℂ)
  let : Countable {z : ℂ // IsIntegral ℚ z} := hs.to_subtype
  infer_instance

/-- Coordinate-wise control follows from the product supremum norm. -/
theorem norm_sub_coordinate_le {n : ℕ} (x : Fin n → ℂ) (γ : AlgebraicTuple n) (j : Vars n) :
    ‖graph x j - (γ j : ℂ)‖ ≤ graphError x γ :=
  norm_le_pi_norm (graph x - fun j ↦ (γ j : ℂ)) j

end ExponentialGraph
