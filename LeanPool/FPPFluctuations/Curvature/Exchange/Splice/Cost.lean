/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-! Real cost and slack comparisons for the restoration inequality (pl:4864–4869). -/

public section

namespace FPPCurvature

/-- Eliminate the real-valued terms from y:key, leaving the excess and the class penalty. -/
theorem splice_restore_excess {V M R N : EReal} {v m a n gain penalty err : ℝ}
    (hV : V = (v : EReal)) (hM : M = (m : EReal))
    (hR : R = (a : EReal)) (hN : N = (n : EReal))
    (hkey : R + M + ((penalty - err : ℝ) : EReal) ≤ N + V + (gain : EReal)) :
    a - n + penalty ≤ v - (m - gain) + err := by
  rw [hV, hM, hR, hN, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hkey
  linarith only [hkey]

/-- At small excess the restored walk must have the prescribed class. The bound also controls its
slack and applies when the excess is negative. -/
theorem splice_class_and_slack {ι : Type*} [DecidableEq ι] {j l : ι}
    {Q ξ s excess err bound : ℝ} (hs : 0 ≤ s)
    (hkey : s + (if l = j then 0 else ξ / 2) * Q ≤ excess + err)
    (hsmall : excess + err < ξ / 2 * Q) (hbound : excess + err ≤ bound) :
    l = j ∧ s ≤ bound := by
  have he : l = j := by
    by_contra hn
    rw [ite_eq_right hn] at hkey
    linarith only [hs, hkey, hsmall]
  rw [ite_eq_left he, zero_mul, add_zero] at hkey
  exact ⟨he, hkey.trans hbound⟩

/-- Combining the ordinary upper competitor and the restored ordinary minimizer gives y:drop. -/
theorem splice_drop_of_costs {v base errUp errDown Q : ℝ}
    (hu : v ≤ base + errUp) (hd : base - errDown ≤ v)
    (huQ : errUp ≤ Q) (hdQ : errDown ≤ Q) :
    |v - base| ≤ Q := by
  exact abs_le.mpr ⟨by linarith only [hd, hdQ], by linarith only [hu, huQ]⟩

end FPPCurvature
