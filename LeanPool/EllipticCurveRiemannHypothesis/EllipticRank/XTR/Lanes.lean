/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Output

/-! # Lanes and testability -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq

variable {I : NSA.Obj.{0}} [HFinite I]

theorem laneTest (small : accuracy.Mod (hcard I)) : Testable (Lane I lanes) := by
  have i : HFinite I := inferInstance
  have h : (hcard (Lane I lanes) : ℝˢ)
      = hexp (lanes * ((hcard I + (1:ℝˢ))*hlog 2)) := by
    standardize with i
    rw [Real.exp_natCast_mul,add_mul,Real.exp_add,one_mul,
      Real.exp_natCast_mul,Real.exp_log (by norm_num)]
    simp [Nat.card_fun]
  have b : (hcard (Lane I lanes):ℝˢ) ≤ Cloud 689000000 := by
    rw [h]; unfold Cloud
    have m : ∀ x y, x ≤ y → hexp x ≤ hexp y := by standardize; simp
    exact m _ _ (by unfold lanes; trop [hlog_two])
  rw [testable_iff_card]; trop

end OAI.NumberTheory.RankCircuits.XTR.Player
