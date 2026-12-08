/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# The product of `p/(p − 1)` over the primes diverges

The product of `p/(p − 1)` over the primes `p < N` is the sum of `1/m` over positive integers
`m` whose prime factors are all strictly below `N`. Tau Ceti proves divergence of this product
with an inclusive cutoff, even after deleting an arbitrary finite set of primes. The strict
cutoff formula uses the empty deleted set.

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

private theorem prime_div_sub_one_eq_inv (p : ℕ) (hp : p.Prime) :
    (p : ℝ) / (p - 1) = (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
  have hp1' : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
  field_simp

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
  · exact prod_congr rfl fun p hp ↦ prime_div_sub_one_eq_inv p (prime_of_mem_primesBelow hp)

theorem tendsto_prod_primesBelow_div_sub_one_atTop :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesBelow, (p : ℝ) / (p - 1)) atTop atTop := by
  have h : Tendsto (fun N : ℕ ↦ ∏ p ∈ N.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) atTop atTop := by
    simpa using tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop (∅ : Finset ℕ)
  refine (h.comp (tendsto_sub_atTop_nat 1)).congr fun N ↦ ?_
  change (∏ p ∈ (N - 1).primesLE, (1 - (p : ℝ)⁻¹)⁻¹) =
    ∏ p ∈ N.primesBelow, (p : ℝ) / (p - 1)
  rw [← primesBelow_eq_primesLE_sub_one]
  exact prod_congr rfl fun p hp ↦ (prime_div_sub_one_eq_inv p (prime_of_mem_primesBelow hp)).symm

end Nat
