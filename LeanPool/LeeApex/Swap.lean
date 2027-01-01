/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Budget

/-! The sum over ordered edges is invariant under interchanging
the first and last positions. -/

@[expose] public section

noncomputable section
open Finset
namespace Apex

variable {n : ℕ}

theorem bill_add (G : Host n) (f g : Cost n) :
    bill G (fun a x y z w => f a x y z w + g a x y z w) = bill G f + bill G g := by
  simp only [bill, mul_add, sum_add_distrib]

theorem bill_mul (G : Host n) (c : ℝ) (f : Cost n) :
    bill G (fun a x y z w => c * f a x y z w) = c * bill G f := by
  simp only [bill, mul_sum, mul_left_comm]

theorem bill_const (G : Host n) (c : ℝ) :
    bill G (fun _ _ _ _ _ => c) = c * mass G := by
  rw [mul_comm]
  simp only [bill, ← sum_mul, mass, D]

private theorem reorder (f : Cost n) :
    (∑ a, ∑ x, ∑ y, ∑ z, ∑ w, f a x y z w) = ∑ x, ∑ y, ∑ z, ∑ a, ∑ w, f a x y z w := by
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem bill_swap (G : Host n) (f : Cost n) :
    bill G (fun a x y z w => f w x y z a) = bill G f := by
  unfold bill
  rw [reorder, reorder (fun a x y z w => edge G a x y z w * f a x y z w)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun a _ => ?_
  rw [edge_swap]

theorem bill_le (G : Host n) (f g : Cost n)
    (hle : ∀ a x y z w, E G a x y (z, w) → f a x y z w ≤ g a x y z w) :
    bill G f ≤ bill G g := by
  refine sum_le_sum fun a _ => sum_le_sum fun x _ => sum_le_sum fun y _ =>
    sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
  unfold edge
  split
  next he => simpa using hle a x y z w he
  simp

end Apex
