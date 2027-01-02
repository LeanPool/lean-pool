/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Time scaling, delays and periods

Reading at `a t + b` moves an event from time `u` to `(u - b) / a`.
Delay and scaling commute only after rescaling the delay.
-/

@[expose] public section

namespace SignalProcessingLib

variable {V : Type*} (x : CTSignal V) {a : ℝ}

theorem affineTime_event (ha : a ≠ 0) (b u : ℝ) :
    affineTime a b x ((u - b) / a) = x u := by
  rw [affineTime, mul_div_cancel₀ _ ha, sub_add_cancel]

theorem affineTime_shift (a b d : ℝ) :
    affineTime a b (shift d x) = affineTime a (b - d) x := by
  funext t
  simp [affineTime, shift, add_sub_assoc]

theorem shift_affineTime (a b d : ℝ) :
    shift d (affineTime a b x) = affineTime a (b - a * d) x := by
  funext t
  simp only [shift, affineTime, mul_sub]
  congr 1
  ring

theorem affineTime_factor (ha : a ≠ 0) (b : ℝ) :
    affineTime a b x = shift (-(b / a)) (affineTime a 0 x) := by
  rw [shift_affineTime, mul_neg, mul_div_cancel₀ _ ha, zero_sub, neg_neg]

theorem affineTime_inverse (ha : a ≠ 0) (b : ℝ) :
    affineTime a⁻¹ (-(b / a)) (affineTime a b x) = x := by
  funext t
  rw [affineTime, affineTime, mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, mul_neg,
    mul_div_cancel₀ _ ha, add_assoc, neg_add_cancel, add_zero]

theorem periodic_affineTime_iff (ha : a ≠ 0) (b T : ℝ) :
    Function.Periodic (affineTime a b x) T ↔ Function.Periodic x (a * T) := by
  constructor
  · intro h t
    have he := h ((t - b) / a)
    simp only [affineTime, mul_add, mul_div_cancel₀ _ ha, add_right_comm (t - b),
      sub_add_cancel] at he
    exact he
  · intro h t
    simp only [affineTime, mul_add, add_right_comm (a * t) (a * T)]
    exact h _

theorem periodic_affineTime_abs_iff (ha : a ≠ 0) (b T : ℝ) :
    Function.Periodic (affineTime a b x) T ↔ Function.Periodic x (|a| * T) := by
  rw [periodic_affineTime_iff x ha]
  rcases ha.lt_or_gt with h | h
  · rw [abs_of_neg h, neg_mul]
    exact ⟨fun hp => hp.neg, fun hp => by simpa only [neg_neg] using hp.neg⟩
  · rw [abs_of_pos h]

variable {x}

theorem FundamentalPeriod.affine {P : ℝ} (h : FundamentalPeriod x P) (ha : a ≠ 0) (b : ℝ) :
    FundamentalPeriod (affineTime a b x) (P / |a|) := by
  have hpos := abs_pos.mpr ha
  refine ⟨div_pos h.1 hpos, ?_, ?_⟩
  · rw [periodic_affineTime_abs_iff x ha, mul_div_cancel₀ _ hpos.ne']
    exact h.2.1
  · intro T hT hp
    rw [div_le_iff₀ hpos, mul_comm]
    exact h.2.2 _ (mul_pos hpos hT) ((periodic_affineTime_abs_iff x ha b T).mp hp)

end SignalProcessingLib
