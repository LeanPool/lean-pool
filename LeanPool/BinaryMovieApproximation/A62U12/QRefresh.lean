/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.BPooling

/-! Register cut: exact invariant law, strictly reciprocal boundary support
and unchanged total departure; the reset is made only at a boundary. -/

@[expose] public section
noncomputable section
namespace A62U12
variable {X Y : Type*} [Fintype X] [Fintype Y]
/-- Mix the transition row from `x` with the common refresh row `ν`, with weight `δ` on refresh. -/
def refresh (K : X → X → ℝ) (ν : X → ℝ) (δ : ℝ) (x y : X) :=
  (1-δ)*K x y + δ*ν y
theorem refresh_stochastic (K : X → X → ℝ) (ν : X → ℝ) (δ : ℝ)
    (hk : ∀ x, ∑ y, K x y = 1) (hn : ∑ y, ν y = 1) (x : X) :
    ∑ y, refresh K ν δ x y = 1 := by
  simp only [refresh,Finset.sum_add_distrib,← Finset.mul_sum,hk,hn]; ring
theorem refresh_invariant (K : X → X → ℝ) (ν : X → ℝ) (δ : ℝ)
    (hk : ∀ y, ∑ x, ν x * K x y = ν y) (hn : ∑ y, ν y = 1) (y : X) :
    ∑ x, ν x*refresh K ν δ x y = ν y := by
  calc
    _ = (1-δ)*(∑ x, ν x*K x y) + δ*ν y*(∑ x, ν x) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _; unfold refresh; ring
    _ = _ := by rw [hk,hn]; ring
omit [Fintype X] in
theorem refresh_positive (K : X → X → ℝ) (ν : X → ℝ) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hK : ∀ x y, 0 ≤ K x y) (hν : ∀ y, 0 < ν y) (x y : X) :
    0 < refresh K ν δ x y :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hd1) (hK x y)) (mul_pos hd (hν y))

theorem boundary_rate_exact (restart : X → Y → ℝ) (K : X → X → ℝ) (ν : X → ℝ)
    (δ e : ℝ) (hk : ∀ x, ∑ y, K x y = 1) (hn : ∑ y, ν y = 1)
    (hα : ∀ x, ∑ y, restart x y = 1) (x : X) :
    ∑ x', ∑ y, e*(refresh K ν δ x x')*restart x' y = e := by
  simp only [← Finset.mul_sum,hα,mul_one,refresh_stochastic K ν δ hk hn,mul_one]

/-- Conditional on the cut grid, weights of the segment-product observations
are unchanged when every allowed segment has the same product marginal. -/
theorem independent_cut_segments {Ω Z : Type*} [Fintype Ω] (cut : Ω → ℝ)
    (hc : ∑ c, cut c = 1) (sites : Finset Z) [DecidableEq Z]
    (split : Ω → Finset (Finset Z)) (joint : Finset Z → ℝ) (p : Z → ℝ)
    (hd : ∀ c, (split c : Set (Finset Z)).PairwiseDisjoint id)
    (hu : ∀ c, (split c).biUnion id = sites)
    (hj : ∀ c s, s ∈ split c → joint s = ∏ z ∈ s, p z) :
    ∑ c, cut c * (∏ s ∈ split c, joint s) = ∏ z ∈ sites, p z := by
  have hseg (c : Ω) : (∏ s ∈ split c, joint s) = ∏ z ∈ sites, p z := by
    rw [← hu c,Finset.prod_biUnion (hd c)]
    exact Finset.prod_congr rfl (hj c)
  simp only [hseg,← Finset.sum_mul,hc,one_mul]
end A62U12
