/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The product of `p/(p − 1)` over the primes diverges

The product of `p/(p − 1)` over the primes `p < N` is the sum of `1/m` over the `N`-smooth
numbers `m`, the numbers whose prime factors are all below `N`. Since `1, …, N − 1` are
`N`-smooth, the product is at least the harmonic sum `1 + 1/2 + ⋯ + 1/(N − 1)`, so it tends to
infinity with `N`.

## Main statements

* `Nat.hasSum_one_div_smoothNumbers`: `∑_{m N-smooth} 1/m = ∏_{p < N} p/(p − 1)`.
* `Nat.tendsto_prod_primesBelow_div_sub_one_atTop`: `∏_{p < N} p/(p − 1) → ∞`.
-/

public section

open Filter Topology Finset

namespace Nat

/-- `m ↦ 1/m`, completely multiplicative. -/
private noncomputable def invHom : ℕ →* ℝ where
  toFun m := (m : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp only [Nat.cast_mul, mul_inv]

theorem hasSum_one_div_smoothNumbers (N : ℕ) :
    HasSum (fun m : N.smoothNumbers ↦ 1 / ((m : ℕ) : ℝ))
      (∏ p ∈ N.primesBelow, (p : ℝ) / (p - 1)) := by
  have hf : ∀ {p : ℕ}, p.Prime → ‖invHom p‖ < 1 := fun {p} hp ↦ by
    change ‖((p : ℝ))⁻¹‖ < 1
    rw [norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf N).2
  convert h using 1
  · funext m
    exact one_div _
  · refine prod_congr rfl fun p hp ↦ ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    have hp0 : (p : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
    have hp1' : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
    change (p : ℝ) / (p - 1) = (1 - (p : ℝ)⁻¹)⁻¹
    field_simp

theorem tendsto_prod_primesBelow_div_sub_one_atTop :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (p : ℝ) / (p - 1)) atTop atTop := by
  have key : ∀ N : ℕ, ∑ i ∈ range N, (1 / ((i : ℝ) + 1)) ≤
      ∏ p ∈ (N + 1).primesBelow, (p : ℝ) / (p - 1) := by
    intro N
    have h := (hasSum_subtype_iff_indicator (f := fun m : ℕ ↦ 1 / (m : ℝ))).mp
      (hasSum_one_div_smoothNumbers (N + 1))
    have hle := sum_le_hasSum (range (N + 1))
      (fun i _ ↦ Set.indicator_nonneg (fun m _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg m)) i) h
    rw [sum_range_succ'] at hle
    have h0 : ((N + 1).smoothNumbers).indicator (fun m : ℕ ↦ 1 / (m : ℝ)) 0 = 0 := by
      simp [Set.indicator_apply]
    rw [h0, add_zero] at hle
    refine le_trans (le_of_eq ?_) hle
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.succ_pos i) (by omega))]
    simp
  exact (tendsto_add_atTop_iff_nat 1).mp
    (tendsto_atTop_mono key Real.tendsto_sum_range_one_div_nat_succ_atTop)

end Nat
