/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Weights

/-! # From the integer scan to a function with nonnegative radial moments -/

public section
namespace Lieb.Shift
open Scalar Real

theorem first_eq (j : ℕ) : (first j:ℝ)/12800 = 1 + (coord j).val := by
  simp only [first, coord, Frac.val_mk, Nat.cast_add]
  push_cast
  ring

theorem plain_eq (j : ℕ) : (plain j:ℝ)/12800 = 1 := by norm_num [plain]

namespace Cell
variable {c : Cell}

theorem sound (hc : c.Regular) (k : ℕ) (hk : k ≤ 320) (ho : (c.scan k).ok = true) :
    Tail c.Allowed (coord (320-k)).val (c.scan k).mass.score (c.scan k).tail.score ∧
      0 ≤ (c.scan k).tail.score := by
  induction k with
  | zero =>
    have he : (coord (320-0)).val = 8 := by norm_num [coord,Frac.val_mk]
    have h : Tail c.Allowed 8 0 0 := Tail.zero fun _ hr => far hc hr
    simpa only [he,scan,Diff.score,Nat.cast_zero,sub_self,zero_div,and_true,le_refl] using
      And.intro h (le_refl (0:ℝ))
  | succ k ih =>
    let j := 320-(k+1)
    have hj : j+1 = 320-k := by omega
    have hj' : j+1 ≤ 320 := by omega
    let H := c.trial (coord (j+1))
    let d := c.error (coord j) (coord (j+1)) H
    rw [scan] at ho
    simp only [Bool.and_eq_true] at ho
    obtain ⟨⟨ho,ht⟩,hd⟩ := ho
    obtain ⟨hT,h₁⟩ := ih (by omega) ho
    rw [← hj] at hT
    rw [scan]
    have h₂ := Diff.score_nonneg hd
    refine ⟨hT.step (coord j).nonneg (coord_mono (Nat.le_succ j))
      (bin hc (coord j) (coord (j+1)) H ht) h₁ h₂ ?_ ?_, h₂⟩
    · rw [Diff.add_score]
      apply add_le_add_left
      simpa only [plain_eq, one_mul] using d.entry_le hj' plain
    · rw [Diff.add_score]
      apply add_le_add_left
      simpa only [first_eq] using d.entry_le hj' first

theorem correction (hc : c.Regular) (h : c.pass = true) :
    ∃ f : ℝ → ℝ, Controlled f ∧ (∀ r, 0 ≤ r → c.Allowed r (f r)) ∧ Gaussian.Radial f := by
  rw [pass, Bool.and_eq_true] at h
  obtain ⟨ho,hm⟩ := h
  obtain ⟨hT,ht⟩ := sound hc 320 le_rfl ho
  rw [show (coord (320-320)).val = 0 by norm_num [coord,Frac.val_mk]] at hT
  exact hT.finish (Diff.score_nonneg hm) ht

end Cell
end Lieb.Shift
