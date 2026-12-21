/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.Geometry
public import LeanPool.ConservedThermalRegister.U3.ShiftChain

/-! # From address-bit entropy information to genuine discrimination

The actual U3 bit-information increment, with base-two entropy, cannot exceed
the TV distance of the thermal law from its half shift. This removes a TV
hypothesis in the successive-origin decoding argument. -/

@[expose] public section

namespace C200.Physical
open Finset U3
noncomputable section

/-- A finite binary fiber retains at least twice its common mass in Shannon bits.
This includes both zero masses without divisions. -/
theorem fiber_overlap_floor (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * min x y ≤ binaryFiber x y := by
  have two : bitTerm 2 = -2 := by
    unfold bitTerm Real.negMulLog
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have one : binaryFiber 1 1 = 2 := by
    norm_num [binaryFiber, show bitTerm 1 = 0 by simp [bitTerm], two]
  have diag (a : ℝ) : binaryFiber a a = 2 * a := by
    simpa [one, mul_comm] using binaryFiber_scale a 1 1
  rcases le_total x y with h | h
  · have hs := binaryFiber_superadditive x x 0 (y - x) hx hx le_rfl (sub_nonneg.mpr h)
    have hz : binaryFiber 0 (y - x) = 0 := by simp [binaryFiber, bitTerm]
    rw [min_eq_left h]
    rw [hz, add_zero, add_zero, show x + (y - x) = y by ring, diag] at hs
    exact hs
  · have hs := binaryFiber_superadditive y y (x - y) 0 hy hy (sub_nonneg.mpr h) le_rfl
    have hz : binaryFiber (x - y) 0 = 0 := by simp [binaryFiber, bitTerm]
    rw [min_eq_right h]
    rw [hz, add_zero, add_zero, show y + (x - y) = x by ring, diag] at hs
    exact hs

/-- The address-bit information increment of U3's actual finite group law is
bounded by the total variation between its two equiprobable noisy lifts. -/
theorem addInfo_le_variation {d : ℕ} (p : G d → ℝ) (w : G d)
    (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1) :
    addInfo p w ≤ variation p (fun x => p (x - w)) := by
  rw [addInfo_fiber _ _ pn]
  unfold variation
  have hold (x : G d) :
      p x + p (x - w) - |p x - p (x - w)| ≤ binaryFiber (p x) (p (x - w)) := by
    have h := fiber_overlap_floor (p x) (p (x - w)) (hp _) (hp _)
    rcases le_total (p x) (p (x - w)) with hl|hl
    · rw [min_eq_left hl] at h; rw [abs_of_nonpos (sub_nonpos.mpr hl)]; linarith
    · rw [min_eq_right hl] at h; rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith
  have hsum := sum_le_sum (s := univ) (fun x _ => hold x)
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_right w p, pn] at hsum
  linarith

end
end C200.Physical
