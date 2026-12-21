/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.APhase

/-! Pooling at every duration, not merely a mean identity. Branches may be
selected by the state reached on a common virtual product. -/

@[expose] public section
noncomputable section
namespace A62U12
variable {X L M : Type*} [Fintype X] [Fintype L] [Fintype M]

/-- Weight offered to the pair of labels `(l,m)` after pooling over states with weights `μ`. -/
def offered (μ : X → ℝ) (b : X → L → M → ℝ) (l : L) (m : M) :=
  ∑ x, μ x * b x l m

theorem offered_partition (μ : X → ℝ) (b : X → L → M → ℝ)
    (hμ : ∑ x, μ x = 1) (hb : ∀ x, ∑ l, ∑ m, b x l m = 1) :
    ∑ l, ∑ m, offered μ b l m = 1 := by
  simp only [offered]
  trans ∑ x, μ x * (∑ l, ∑ m, b x l m)
  · simp only [Finset.mul_sum]
    trans ∑ l, ∑ x, ∑ m, μ x * b x l m
    · apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  · simpa [hb] using hμ

theorem exact_density_pool (μ : ℝ → X → ℝ) (b : X → L → M → ℝ)
    (p : M → ℝ) (hp : ∀ m, p m ≠ 0)
    (hμ : ∀ t, ∑ x, μ t x = 1) (hb : ∀ x, ∑ l, ∑ m, b x l m = 1)
    (t : ℝ) :
    (∑ m, p m * (Real.exp (-t) * (∑ l, offered (μ t) b l m) / p m)) =
    Real.exp (-t) := by
  have hc (m : M) (a : ℝ) : p m * (a / p m) = a := by field_simp [hp]
  simp only [hc, ← Finset.mul_sum]
  rw [Finset.sum_comm, offered_partition _ _ (hμ t) hb, mul_one]

/-- A stochastic recoloring of the mark cannot change the level distribution. -/
theorem recolor_level (w : M → ℝ) (R : M → M → ℝ) (hr : ∀ i, ∑ j, R i j = 1) :
    (∑ j, ∑ i, w i * R i j) = ∑ i, w i := by
  rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hr, mul_one]
end A62U12
