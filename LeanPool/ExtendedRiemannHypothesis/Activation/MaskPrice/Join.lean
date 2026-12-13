/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Price.View.Basic

/-!
# Accumulating cost estimates on views
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-- Iterate a price inequality for joining a single view. -/
public theorem price_join_le_add {S X : Type} {I R : Type*} [Fintype I]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (f : View S X → R) (V : View S X) (u : I → View S X) (cost : I → R)
    (h : ∀ W ≥ V, ∀ i, f (W ⊔ u i) ≤ f W + cost i) :
    f (V ⊔ join u) ≤ f V + ∑ i, cost i := by
  classical
  rw [join_eq_sup]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_comm (u i), ← sup_assoc, Finset.sum_insert hi,
      add_comm (cost i), ← add_assoc]
    exact (h _ le_sup_left i).trans (add_le_add_left ih _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
