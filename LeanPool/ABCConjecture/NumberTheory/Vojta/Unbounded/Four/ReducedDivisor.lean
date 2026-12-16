/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.Divisor

/-!
# Reduced divisor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four


variable {F : Type} [Field F] [Algebra K F] (s : Finset (Place F))

open Classical in
/-- The divisor with coefficient one exactly at the places in the given finite set. -/
def reduced : Divisor F :=
  ⟨s, fun P => if P ∈ s then 1 else 0, by simp⟩

@[simp] lemma support_reduced : (reduced s).support = s := rfl

open Classical in
lemma reduced_apply (P) : reduced s P = if P ∈ s then 1 else 0 := rfl

lemma reduced_nonneg : 0 ≤ reduced s := fun P => by
  rw [Finsupp.coe_zero, Pi.zero_apply, reduced_apply]
  split <;> simp

@[simp] lemma deg_reduced : deg (reduced s) = s.card := by
  rw [deg_apply, support_reduced, Finset.sum_congr rfl
    (show ∀ P ∈ s, reduced s P = 1 from fun _ h => ite_eq_left h)]
  simp

end OAI.NumberTheory.Vojta.Unbounded.Four
