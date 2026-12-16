/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.ExceptionalEquation
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.GenericFunctionField
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.HigherAbc.LocalHeight

/-!
# Higher abc from the relative Jacobian inequality

The Jacobian estimate controls generic sequences. Normalization and extraction
give a single rational equation outside which the estimate is uniform.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc

private theorem generic (jt : RelativeJacobianBound) : GenericBound := by
  intro m ι u F E _ _ _ _ _ a H hdeg hsum hne h1 hlim hcheap hdense δ hδ
  obtain ⟨K, _, _, _, x, φ, htb, hxne, hxsum, hx, hht⟩ :=
    exists_function_field u a hsum hne h1 hlim hdense
  have bound := score_bound jt hdeg hlim hcheap htb hxsum hxne φ (fun i => a i ∘ Fin.succ) hx hht hδ
  filter_upwards [bound] with i hb
  obtain ⟨sel, h⟩ := height_score (hsum i) (hne i) (h1 i)
  rw [← sub_le_iff_le_add, add_assoc, ← sub_le_iff_le_add']
  exact h.trans (hb sel)

/-- The relative Jacobian inequality implies the sharp higher abc inequality. -/
public theorem of_relativeJacobian (jt : RelativeJacobianBound) : SharpHigherAbc :=
  reduction (extract (generic jt))

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc
