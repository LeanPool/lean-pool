/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.LinearCombination

/-!
# The sum of `1/nᵐ` over the odd numbers

If `∑ 1/nᵐ = z`, then the even terms sum to `z/2ᵐ`, so the odd terms sum to `(1 − 2⁻ᵐ) z`:
for `m ≥ 2` this is the relation `λ(m) = (1 − 2⁻ᵐ) ζ(m)` between Dirichlet's lambda function
and the zeta function, stated for any exponent and any value of the sum.

## Main statements

* `hasSum_one_div_two_mul_add_one_pow`: if `∑ 1/nᵐ = z` then `∑ 1/(2k + 1)ᵐ = z − z/2ᵐ`.
-/

public section

theorem hasSum_one_div_two_mul_add_one_pow {m : ℕ} {z : ℝ}
    (hz : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ m) z) :
    HasSum (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ m) (z - z / 2 ^ m) := by
  have he : HasSum (fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℝ) ^ m) (z / 2 ^ m) := by
    convert hz.div_const (2 ^ m) using 1
    funext k
    push_cast
    rw [mul_pow, div_div, mul_comm ((k : ℝ) ^ m)]
  have hs : Summable (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ m) :=
    hz.summable.comp_injective (i := fun k : ℕ ↦ 2 * k + 1) fun x y hxy ↦ by
      have : 2 * x + 1 = 2 * y + 1 := hxy
      omega
  have h := HasSum.even_add_odd (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ m) he hs.hasSum
  have e : (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ m) =
      fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ m := by
    funext k
    simp
  rw [e]
  convert hs.hasSum using 1
  linear_combination hz.unique h
