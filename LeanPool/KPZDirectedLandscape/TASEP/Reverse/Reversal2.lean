/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Reversal

/-! The geometric weights telescope to a factor depending only on the two endpoints.
Reversal then reindexes a finite sum. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem reverse_endpoint_weight (z w x : ℤ) :
    (2 : ℝ) ^ (z - w) * (2 : ℝ) ^ (w - x) = (2 : ℝ) ^ (z - x) := by
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

open Classical in
private theorem reverse_downPay_eq_sum (z : ℤ) (k : ℕ) (x : ℤ) (f : List ℤ → ℝ) :
    reverseDownPay z k x f = ∑ p ∈ reverseDownPaths z k x, (2 : ℝ) ^ (z - x) * f p := by
  induction k generalizing x f with
  | zero =>
    by_cases h : x = z
    · subst x
      simp [reverseDownPay, reverseDownPaths]
    · simp [reverseDownPay, reverseDownPaths, h]
  | succ k ih =>
    rw [reverseDownPay, reverseDownPaths, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro w hw
      rw [ih, Finset.sum_image (fun _ _ _ _ h => List.cons.inj h |>.2), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _hp
      rw [qPower_one, ite_eq_left (Finset.mem_Ico.mp hw).2, ← mul_assoc, mul_comm
        ((2 : ℝ) ^ (w - x)) ((2 : ℝ) ^ (z - w)), reverse_endpoint_weight]
    · intro w _hw u _hu hne
      apply Finset.disjoint_left.mpr
      intro p hp hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hq
      have he := (List.cons.inj hab).2
      subst b
      exact hne (((reverse_mem_downPaths z k w a).mp ha).2.2.symm.trans
        ((reverse_mem_downPaths z k u a).mp hb).2.2)

open Classical in
private theorem reverse_upPay_eq_sum (x : ℤ) (k : ℕ) (z : ℤ) (f : List ℤ → ℝ) :
    reverseUpPay x k z f = ∑ p ∈ reverseUpPaths x k z, (2 : ℝ) ^ (z - x) * f p := by
  induction k generalizing z f with
  | zero =>
    by_cases h : z = x
    · subst z
      simp [reverseUpPay, reverseUpPaths]
    · simp [reverseUpPay, reverseUpPaths, h]
  | succ k ih =>
    rw [reverseUpPay, reverseUpPaths, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro w hw
      rw [ih, Finset.sum_image (fun _ _ _ _ h => List.cons.inj h |>.2), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _hp
      rw [qPower_one, ite_eq_left (Finset.mem_Ioc.mp hw).1, ← mul_assoc, reverse_endpoint_weight]
    · intro w _hw u _hu hne
      apply Finset.disjoint_left.mpr
      intro p hp hq
      obtain ⟨a, _ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨b, _hb, hba⟩ := Finset.mem_image.mp hq
      exact hne (List.cons.inj hba).1.symm

open Classical in
theorem reverse_upPay_eq_downPay (x z : ℤ) (k : ℕ) (f g : List ℤ → ℝ)
    (hpay : ∀ p : List ℤ, p.length = k → f p = g p.reverse) :
    reverseUpPay x k z f = reverseDownPay z k x g := by
  rw [reverse_upPay_eq_sum, reverse_downPay_eq_sum]
  refine Finset.sum_bij (fun p _ => p.reverse) (fun p hp =>
    (reverse_mem_upPaths_iff_reverse_down x z k p).mp hp) ?_ ?_ ?_
  · intro p _hp q _hq he
    simpa only [List.reverse_reverse] using congrArg List.reverse he
  · intro p hp
    refine ⟨p.reverse, (reverse_mem_upPaths_iff_reverse_down x z k p.reverse).mpr ?_,
      List.reverse_reverse _⟩
    rwa [List.reverse_reverse]
  · intro p hp
    rw [hpay p ((reverse_mem_upPaths x k z p).mp hp).1]

end KPZDirectedLandscape.TASEP
