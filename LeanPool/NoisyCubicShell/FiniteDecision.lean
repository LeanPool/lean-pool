/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Finite Decision -/

@[expose] public section

namespace U1.N5

open Finset

attribute [local instance] Classical.propDecidable

/-- The two posterior signed masses after the noisy corner is read. -/
def posteriorScore (δ a b : ℝ) : ℝ :=
  max |a| (δ * |b|)

theorem posteriorScore_nonneg (δ a b : ℝ) : 0 ≤ posteriorScore δ a b :=
  (abs_nonneg a).trans (le_max_left _ _)

theorem posteriorScore_sign_mul (δ a b σ τ : ℝ) (hσ : |σ| = 1) (hτ : |τ| = 1) :
    posteriorScore δ (σ * a) (τ * b) = posteriorScore δ a b := by
  simp only [posteriorScore, abs_mul, hσ, hτ, one_mul]

theorem posteriorScore_le_perturbed {δ : ℝ} (hδ : 0 ≤ δ) (a b c d : ℝ) :
    posteriorScore δ a b ≤ posteriorScore δ c d + |a - c| + δ * |b - d| :=
  by
  have ha := abs_sub_abs_le_abs_sub a c
  have hb := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub b d) hδ
  have hc : |c| ≤ posteriorScore δ c d := le_max_left _ _
  have hd : δ * |d| ≤ posteriorScore δ c d := le_max_right _ _
  have he := mul_nonneg hδ (abs_nonneg (b - d))
  apply max_le
  · linarith [abs_nonneg (a - c)]
  · linarith [abs_nonneg (a - c)]

theorem posteriorScore_lipschitz {δ : ℝ} (hδ : 0 ≤ δ) (a b c d : ℝ) :
    |posteriorScore δ a b - posteriorScore δ c d| ≤ |a - c| + δ * |b - d| :=
  by
  have h₁ := posteriorScore_le_perturbed hδ a b c d
  have h₂ := posteriorScore_le_perturbed hδ c d a b
  rw [abs_sub_comm c a, abs_sub_comm d b] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem posteriorScore_add_le {δ : ℝ} (hδ : 0 ≤ δ) (a b c d : ℝ) :
    posteriorScore δ (a + c) (b + d) ≤ posteriorScore δ a b + posteriorScore δ c d := by
  apply max_le
  · exact (abs_add_le a c).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · calc
      δ * |b + d| ≤ δ * (|b| + |d|) := mul_le_mul_of_nonneg_left (abs_add_le b d) hδ
      _ = δ * |b| + δ * |d| := mul_add _ _ _
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

theorem posteriorScore_sum_le {ι : Type*} {δ : ℝ} (hδ : 0 ≤ δ) (s : Finset ι) (a b : ι → ℝ) :
    posteriorScore δ (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, posteriorScore δ (a i) (b i) :=
  by
  classical
    induction s using Finset.induction_on with
  | empty => simp [posteriorScore]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (posteriorScore_add_le hδ _ _ _ _).trans (add_le_add le_rfl ih)

/-- Refined data cannot lower the corner decision value. Each old atom is the
sum of its finer atoms for both signed target masses. -/
theorem posteriorScore_refinement {ι κ : Type*} [Fintype ι] [Fintype κ] {δ : ℝ} (hδ : 0 ≤ δ)
    (r : ι → κ) (a b : ι → ℝ) :
    (∑ c, posteriorScore δ (∑ i with r i = c, a i) (∑ i with r i = c, b i)) ≤
      ∑ i, posteriorScore δ (a i) (b i) :=
  by
  classical
    calc
    _ ≤ ∑ c, ∑ i with r i = c, posteriorScore δ (a i) (b i) :=
      sum_le_sum fun c _ => posteriorScore_sum_le hδ _ _ _
    _ = _ := Finset.sum_fiberwise univ r _

theorem posteriorScore_of_bounds {δ m a b : ℝ} (hδ : δ ≤ 1) (hδ₀ : 0 ≤ δ) (hm : 0 ≤ m)
    (ha : |a| ≤ m) (hb : |b| ≤ m) : posteriorScore δ a b ≤ m :=
  by
  apply max_le ha
  exact (mul_le_mul_of_nonneg_left hb hδ₀).trans (mul_le_of_le_one_left hm hδ)

/-- Uniform bounded signs give a decision value bounded by the total probability
mass, including after a data map with repeated fibers. -/
theorem posteriorScore_probability_bound {ι κ : Type*} [Fintype ι] [Fintype κ] {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (μ x z : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hx : ∀ i, |x i| ≤ 1)
    (hz : ∀ i, |z i| ≤ 1) (r : ι → κ) :
    (∑ c, posteriorScore δ (∑ i with r i = c, μ i * x i) (∑ i with r i = c, μ i * z i)) ≤
      ∑ i, μ i :=
  by
  classical
    calc
    _ ≤ ∑ c, ∑ i with r i = c, μ i := by
      apply sum_le_sum
      intro c _
      apply posteriorScore_of_bounds hδ₁ hδ₀ (sum_nonneg fun i _ => hμ i)
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hμ i)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i) (hμ i)
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hμ i)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hz i) (hμ i)
    _ = _ := Finset.sum_fiberwise univ r _

end U1.N5
