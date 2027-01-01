/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.TotalMass

/-! # Uniform potential-range bounds for general positive payoffs -/

@[expose] public section

open Matrix

namespace C19FeynmanKac

noncomputable section

/-- A payoff lying between two nonnegative constants stays between the
corresponding exponential survival envelopes for the actual spatial
potential range. This is stronger than the unit-payoff survival theorem. -/
theorem killedKernel_payoff_range (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t lo hi a b : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hlo0 : 0 ≤ lo) (hlo : ∀ x, lo ≤ V x) (hhi : ∀ x, V x ≤ hi)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hhiRate : 24 / 19 + hi ≤ rate)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hflo : ∀ x, a ≤ f x) (hfhi : ∀ x, f x ≤ b)
    (x : Site L) :
    a * Real.exp (-t * hi) ≤ (killedKernel L V t *ᵥ f) x ∧
      (killedKernel L V t *ᵥ f) x ≤ b * Real.exp (-t * lo) := by
  have hV0 (z : Site L) : 0 ≤ V z := hlo0.trans (hlo z)
  have hkpos (y : Site L) :=
    killedKernel_nonneg L V hrate ht hV0 hV x y
  have hrow := killedKernel_row_mass_sandwich L V
    hrate ht hlo hhi hV hhiRate x
  have hpointlo : a * (∑ y, killedKernel L V t x y) ≤
      (killedKernel L V t *ᵥ f) x := by
    change a * (∑ y, killedKernel L V t x y) ≤
      ∑ y, killedKernel L V t x y * f y
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (hflo y) (hkpos y)
  have hpointhi : (killedKernel L V t *ᵥ f) x ≤
      b * (∑ y, killedKernel L V t x y) := by
    change (∑ y, killedKernel L V t x y * f y) ≤
      b * (∑ y, killedKernel L V t x y)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (hfhi y) (hkpos y)
  exact ⟨(mul_le_mul_of_nonneg_left hrow.1 ha).trans hpointlo,
    hpointhi.trans (mul_le_mul_of_nonneg_left hrow.2 hb)⟩

/-- For an arbitrary nonnegative payoff, the total surviving amount is
between the two exponential rates set by the actual potential range. -/
theorem killedKernel_total_range (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t lo hi : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hlo : ∀ x, lo ≤ V x) (hhi : ∀ x, V x ≤ hi)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hhiRate : 24 / 19 + hi ≤ rate)
    (hf : ∀ x, 0 ≤ f x) :
    Real.exp (-t * hi) * (∑ x, f x) ≤
      (∑ x, (killedKernel L V t *ᵥ f) x) ∧
      (∑ x, (killedKernel L V t *ᵥ f) x) ≤
        Real.exp (-t * lo) * (∑ x, f x) := by
  rw [killedKernel_total_duality]
  have hcol (y : Site L) :
      Real.exp (-t * hi) ≤ ∑ x, killedKernel L V t x y ∧
      (∑ x, killedKernel L V t x y) ≤ Real.exp (-t * lo) := by
    rw [killedKernel_column_row]
    exact killedKernel_row_mass_sandwich L V
      hrate ht hlo hhi hV hhiRate y
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_right (hcol y).1 (hf y)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_right (hcol y).2 (hf y)

/-- A positive spatial killing floor gives exponential decay of the total
absolute amount of arbitrary signed data. The rate is supplied by the
potential itself, not by a fitted relaxation constant. -/
theorem killedKernel_signed_l1_decay (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t lo hi : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hlo0 : 0 ≤ lo) (hlo : ∀ x, lo ≤ V x)
    (hhi : ∀ x, V x ≤ hi)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hhiRate : 24 / 19 + hi ≤ rate) :
    (∑ x, |(killedKernel L V t *ᵥ f) x|) ≤
      Real.exp (-t * lo) * (∑ x, |f x|) := by
  have hV0 (x : Site L) : 0 ≤ V x := hlo0.trans (hlo x)
  have hdom : (∑ x, |(killedKernel L V t *ᵥ f) x|) ≤
      ∑ x, (killedKernel L V t *ᵥ (fun y => |f y|)) x := by
    apply Finset.sum_le_sum
    intro x _
    exact killedKernel_abs_payoff_le L V f hrate ht hV0 hV x
  have hrange := (killedKernel_total_range L V
    (fun x => |f x|) hrate ht hlo hhi hV hhiRate
    (fun x => abs_nonneg (f x))).2
  exact hdom.trans hrange

/-- The same potential floor gives a sitewise exponential envelope for
signed data with a uniform initial magnitude bound. -/
theorem killedKernel_signed_linf_decay (L : ℕ) [NeZero L]
    (V f : Site L → ℝ) {rate t lo hi c : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hlo0 : 0 ≤ lo) (hlo : ∀ x, lo ≤ V x)
    (hhi : ∀ x, V x ≤ hi)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hhiRate : 24 / 19 + hi ≤ rate)
    (hc : 0 ≤ c) (hf : ∀ x, |f x| ≤ c)
    (x : Site L) :
    |(killedKernel L V t *ᵥ f) x| ≤ c * Real.exp (-t * lo) := by
  have hV0 (y : Site L) : 0 ≤ V y := hlo0.trans (hlo y)
  have hdom := killedKernel_abs_payoff_le L V f hrate ht hV0 hV x
  have hrange := (killedKernel_payoff_range L V
    (fun y => |f y|) hrate ht hlo0 hlo hhi hV hhiRate
    (by norm_num) hc (fun y => abs_nonneg (f y)) hf x).2
  exact hdom.trans hrange

end
end C19FeynmanKac
