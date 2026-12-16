/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.FiniteSupport
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.Divisor

/-!
# The divisor theory of curve function fields
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace FunctionField

open Module

open IntermediateField

public instance divisorTheory : DivisorTheory where
  toFinitenessOfSupport := support
  fdeg_eq {F} _ _ _ x hx := by
    -- Adjoin equality as in FunctionField/Degree.
    have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    obtain ⟨s, hs, h⟩ := zeros hx.inv
    have heq : (poles x).support = s := by
      ext P
      rw [hs, Finsupp.mem_support_iff, Ne, poles_apply_eq_zero, Place.Reg, P.ord_inv]
      omega
    rw [← Int.ofNat_inj, ← deg_poles, deg_apply, heq, ← he, ← h]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [hs, P.ord_inv, neg_pos] at hP
    rw [poles_apply_of_neg hP, P.ord_inv]
  separate := separate

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four
