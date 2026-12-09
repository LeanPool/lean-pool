/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Algebra.Order.Ring.Nat

/-!
# The sum of `1/nᵐ` over the odd numbers

Over a field with a topological ring structure, if `∑ 1/nᵐ = z`, the even terms sum to
`z/2ᵐ` and the odd terms sum to `z − z/2ᵐ`. Over the reals with `m ≥ 2`, this gives the relation
`λ(m) = (1 − 2⁻ᵐ) ζ(m)` between Dirichlet's lambda function and the zeta function.

## Main statements

* `hasSum_one_div_two_mul_add_one_pow`: if `∑ 1/nᵐ = z` then `∑ 1/(2k + 1)ᵐ = z − z/2ᵐ`.
-/

public section

theorem hasSum_one_div_two_mul_add_one_pow {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {m : ℕ} {z : K}
    (hz : HasSum (fun n : ℕ ↦ 1 / (n : K) ^ m) z) :
    HasSum (fun k : ℕ ↦ 1 / (2 * k + 1 : K) ^ m) (z - z / 2 ^ m) := by
  let f : ℕ → K := fun n ↦ 1 / (n : K) ^ m
  have evenSum : HasSum (fun k : ℕ ↦ f (2 * k)) (z / 2 ^ m) := by
    simpa only [f, Nat.cast_mul, Nat.cast_two, mul_pow, div_div, mul_comm (2 ^ m : K)]
      using hz.div_const (2 ^ m)
  have evenInjective := mul_right_injective₀ (two_ne_zero' ℕ)
  have oddInjective := (add_left_injective (1 : ℕ)).comp evenInjective
  have evenSubtypeSum := (evenInjective.hasSum_range_iff (f := f)).2 evenSum
  have oddSubtypeSum := (HasSum.hasSum_iff_compl (f := f) (a₂ := z) evenSubtypeSum).mp hz
  rw [range_two_mul, Nat.isCompl_even_odd.compl_eq, ← range_two_mul_add_one] at oddSubtypeSum
  have oddSum : HasSum (fun k : ℕ ↦ f (2 * k + 1)) (z - z / 2 ^ m) :=
    (oddInjective.hasSum_range_iff (f := f) (a := z - z / 2 ^ m)).mp oddSubtypeSum
  simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one] using oddSum
