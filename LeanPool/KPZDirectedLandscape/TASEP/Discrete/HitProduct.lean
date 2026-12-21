/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Endpoints2

/-! The terminal particle is a lower support bound for any strict-hit reward. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem discrete_strictHitSum_eq_zero_of_le (L : ℤ)
    (reward : ℕ+ → ℤ → ℝ) (bs : List ℤ) (hbs : ∀ b ∈ bs, L ≤ b)
    (x : ℤ) (hx : x ≤ L) : strictHitSum L reward bs x = 0 := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    rw [strictHitSum, ite_eq_right (not_lt.mpr (hx.trans (hbs b (List.mem_cons_self ..))))]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hw' := Finset.mem_Ioo.mp hw
    omega

open Classical in
theorem discrete_strictHitSum_particlePrefix_eq_zero {N : ℕ} (y : Config N)
    (n : Fin N) (reward : ℕ+ → ℤ → ℝ) (x : ℤ) (hx : x ≤ y.val n) :
    strictHitSum (y.val n) reward (particlePrefix y n) x = 0 :=
  discrete_strictHitSum_eq_zero_of_le (y.val n) reward (particlePrefix y n)
    (reverse_particlePrefix_lower y n) x hx

open Classical in
theorem discrete_strictHitSum_mul_left (c : ℝ) (L : ℤ) (reward : ℕ+ → ℤ → ℝ)
    (bs : List ℤ) (x : ℤ) :
    strictHitSum L (fun n z => c * reward n z) bs x = c * strictHitSum L reward bs x := by
  induction bs generalizing x with
  | nil => simp only [strictHitSum, mul_zero]
  | cons b bs ih =>
    by_cases hx : b < x
    · simp only [strictHitSum, ite_eq_left hx]
    · simp only [strictHitSum, ite_eq_right hx, ih, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end KPZDirectedLandscape.TASEP
