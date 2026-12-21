/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Check

/-! # The retained-shift inequality at frame cap 15/4 -/

public section

namespace Lieb.Response
open Lieb.Response.Bound

theorem condition : Condition := by
  intro x q hx hq hu h
  change Holds x q
  rcases h with ⟨rfl,hx'⟩ | he
  · rcases le_total x (6/1000) with h|h
    · exact small_shift hx h
    have hl : (shift 0).val ≤ x := by norm_num [shift, Scalar.Frac.val_mk]; linarith
    have hh : x ≤ (shift 512).val := by norm_num [shift, Scalar.Frac.val_mk]; linarith
    obtain ⟨i,hi,h₁,h₂⟩ := bracket shift (by decide : 0 < 512) hl hh
    exact (first_contains i h₁ h₂).sound (checked i hi).1
  · rcases le_total q (4/100) with h|h
    · exact small_retention hq h he
    have hl : (weight 0).val ≤ q := by norm_num [weight, Scalar.Frac.val_mk]; linarith
    have hh : q ≤ (weight 512).val := by norm_num [weight, Scalar.Frac.val_mk]; linarith
    obtain ⟨i,hi,h₁,h₂⟩ := bracket weight (by decide : 0 < 512) hl hh
    exact (second_contains hi h₁ h₂ he).sound (checked i hi).2

end Lieb.Response
