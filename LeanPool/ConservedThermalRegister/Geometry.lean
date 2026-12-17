/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.TwoLift

/-! # Geometry -/

@[expose] public section
namespace C200.Physical
open Finset
noncomputable section
variable {X : Type*} [Fintype X]

/-- Total variation on a finite alphabet, with the statistical distance convention. -/
def variation (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

/-- The sharp TV--overlap circle bound for two arbitrary real probability mass functions. -/
theorem variation_overlap_circle (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :
    (variation p q) ^ 2 + (overlap p q) ^ 2 ≤ 1 := by
  classical
  let a := fun x => Real.sqrt (p x)
  let b := fun x => Real.sqrt (q x)
  have ha (x) : a x ^ 2 = p x := Real.sq_sqrt (hp x)
  have hb (x) : b x ^ 2 = q x := Real.sq_sqrt (hq x)
  have sab : ∑ x, a x * b x = overlap p q := by
    unfold overlap
    exact sum_congr rfl (fun x _ => (Real.sqrt_mul (hp x) _).symm)
  have hd : (∑ x, |a x - b x| * (a x + b x)) = 2 * variation p q := by
    unfold variation
    rw [show 2 * ((∑ x, |p x - q x|) / 2) = (∑ x, |p x - q x|) by ring]
    apply sum_congr rfl; intro x _
    have hn : 0 ≤ a x + b x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_of_nonneg hn, ← abs_mul, sub_mul, mul_add, mul_add]
    rw [← ha, ← hb]; congr 1; ring
  have minus : ∑ x, |a x - b x| ^ 2 = 2 - 2 * overlap p q := by
    calc
      _ = ∑ x, (p x + q x - 2 * (a x * b x)) := by
        apply sum_congr rfl; intro x _
        rw [sq_abs, ← ha, ← hb]; ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, pn, qn, sab]; ring
  have plus : ∑ x, (a x + b x) ^ 2 = 2 + 2 * overlap p q := by
    calc
      _ = ∑ x, (p x + q x + 2 * (a x * b x)) := by
        apply sum_congr rfl; intro x _
        rw [← ha, ← hb]; ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, pn, qn, sab]; ring
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun x => |a x - b x|) (fun x => a x + b x)
  rw [hd, minus, plus] at h
  nlinarith

/-- If the thermal charge laws distinguish the two lifts in TV by at least C,
the actual maximum-likelihood test on K projected reports has error at most β^K/2,
where β = √(1-C²). -/
theorem projectedTest_le (K : ℕ) (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1)
    {C : ℝ} (hC : 0 ≤ C) (hTV : C ≤ variation p q) :
    testError K p q ≤ (Real.sqrt (1 - C ^ 2)) ^ K / 2 := by
  have bounds := variation_overlap_circle p q hp hq pn qn
  have sqbound := pow_le_pow_left₀ hC hTV 2
  have hb : overlap p q ≤ Real.sqrt (1 - C ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  exact (testError_le _ _ _ hp hq).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) hb _) (by norm_num))
end
end C200.Physical
