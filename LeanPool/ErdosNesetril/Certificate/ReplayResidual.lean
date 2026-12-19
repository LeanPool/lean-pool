/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayConclusion

/-! Check the sign of each entry of a replayed residual coefficient table. -/

@[expose] public section

namespace EN.Certificate

/-- Check the exact zero and strict slack conditions on the residual rows. -/
def replayResidualOK (isPentagon : PatternKey → Bool) (rows : List (PatternKey × ℚ)) : Bool :=
  rows.all fun (key, q) => if isPentagon key then q == 0 else decide (q ≤ -strictSlack)

theorem replayResidualOK_append (isPentagon : PatternKey → Bool) (u v : List (PatternKey × ℚ)) :
    replayResidualOK isPentagon (u ++ v) =
      (replayResidualOK isPentagon u && replayResidualOK isPentagon v) := by
  simp only [replayResidualOK, List.all_append]

theorem replayResidualOK_bounds (isPentagon : PatternKey → Bool) (rows : List (PatternKey × ℚ))
    (residual : CoefficientTable) (hc : ∀ K, (serialize K, coefficient residual K) ∈ rows)
    (hpentagon : ∀ K : Pattern, isPentagon (serialize K) = true ↔ K ∈ P5)
    (h : replayResidualOK isPentagon rows = true) :
    (∀ K ∈ P5, coefficient residual K = 0) ∧
      (∀ K ∉ P5, coefficient residual K ≤ -strictSlack) := by
  constructor
  · intro K hK
    have hk := List.all_eq_true.mp h _ (hc K)
    simpa [(hpentagon K).mpr hK] using hk
  · intro K hK
    have hk := List.all_eq_true.mp h _ (hc K)
    have hout : isPentagon (serialize K) = false :=
      Bool.eq_false_iff.mpr fun he => hK ((hpentagon K).mp he)
    simpa [hout] using hk

end EN.Certificate
