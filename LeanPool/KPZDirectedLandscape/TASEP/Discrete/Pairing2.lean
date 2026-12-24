/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! A summable pairing passes through all the finite branches of the strict-hit recursion. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem discrete_hasSum_strictHitSum_mul {f : ℕ+ → ℤ → ℤ → ℝ}
    {r : ℤ → ℝ} {g : ℕ+ → ℤ → ℝ}
    (h : ∀ n z, HasSum (fun w => f n z w * r w) (g n z))
    (L : ℤ) (bs : List ℤ) (x : ℤ) :
    HasSum (fun w => strictHitSum L (fun n z => f n z w) bs x * r w)
      (strictHitSum L g bs x) := by
  induction bs generalizing x with
  | nil => simpa only [strictHitSum, zero_mul] using (hasSum_zero : HasSum (fun _ : ℤ => (0 : ℝ)) 0)
  | cons b bs ih =>
    by_cases hx : b < x
    · simpa only [strictHitSum, ite_eq_left hx] using h ⟨bs.length + 1, Nat.succ_pos _⟩ x
    · simp only [strictHitSum, ite_eq_right hx]
      refine (hasSum_sum (s := Finset.Ioo L x)
        (fun v _ => (ih v).mul_left (qPower 1 x v))).congr_fun fun w => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

end KPZDirectedLandscape.TASEP
