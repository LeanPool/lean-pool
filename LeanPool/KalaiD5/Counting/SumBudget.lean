/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A zero-deficit budget for finite sums

If `ε ≥ 0` on a finite set `s`, `d` vanishes wherever `ε` does, `∑ ε ≤ 1` and `∑ d = 0`, then `d`
vanishes on all of `s`: at most one index can have `ε ≥ 1`, and `d` vanishes at every other index.
-/

@[expose] public section

/-- If `ε ≥ 0` on `s`, `d = 0` wherever `ε = 0`, `∑ ε ≤ 1` and
`∑ d = 0`, then `d = 0` on all of `s`. -/
theorem Finset.eq_zero_of_sum_le_one_of_sum_eq_zero {ι : Type*} (s : Finset ι) (ε d : ι → ℤ)
    (hε : ∀ i ∈ s, 0 ≤ ε i) (hd : ∀ i ∈ s, ε i = 0 → d i = 0)
    (hE : ∑ i ∈ s, ε i ≤ 1) (hD : ∑ i ∈ s, d i = 0) : ∀ i ∈ s, d i = 0 := by
  intro i₀ hi₀
  by_contra hne
  have hε₀ : ε i₀ ≠ 0 := fun h ↦ hne (hd i₀ hi₀ h)
  -- `ε i₀ ≥ 1`, so `ε` vanishes off `i₀`, hence so does `d`
  have hoff : ∀ j ∈ s, j ≠ i₀ → ε j = 0 := fun j hj hji ↦ by
    have := Finset.add_le_sum hε hi₀ hj (Ne.symm hji)
    have := hε i₀ hi₀
    have := hε j hj
    omega
  rw [Finset.sum_eq_single_of_mem i₀ hi₀ fun j hj hji ↦ hd j hj (hoff j hj hji)] at hD
  exact hne hD
