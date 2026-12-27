/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Budget

/-! Summing costs over ordered edges and their lower - dimensional marginals. -/

@[expose] public section

open Finset
namespace Apex

variable {n : ℕ}

open scoped Classical in
theorem bill_xz (G : Host n) (f : Cost n) :
    bill G (fun a x y z w => f a x z y w) = bill G f := by
  unfold bill
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
  apply congrArg (· * f a x z y w)
  exact edge_eq G (by ext; simp only [mem_insert, mem_singleton]; tauto)

open scoped Classical in
theorem bill_yz (G : Host n) (f : Cost n) :
    bill G (fun a x y z w => f a y z x w) = bill G f := by
  rw [← bill_xz G f]
  unfold bill
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ =>
    sum_congr rfl fun w _ => ?_
  apply congrArg (· * f a y z x w)
  exact edge_eq G (by ext; simp only [mem_insert, mem_singleton]; tauto)

open scoped Classical in
private theorem charge {x : ℝ} (hx : 0 ≤ x) (d : ℝ) : d * (x / d) ≤ x := by
  by_cases hd : d = 0
  · simpa only [hd, zero_mul] using hx
  exact (mul_div_cancel₀ x hd).le

open scoped Classical in
theorem unit_total (G : Host n) (j : ℕ) :
    bill G (fun a x y z _ => unitScore G j a x y z) ≤ total G j := by
  unfold bill total
  refine sum_le_sum fun a _ => sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  rw [← sum_mul, ← L_sum]
  exact charge (score_nonneg ..) _

end Apex
