/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Bin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds on the prime mass of slots

The upper Chebyshev bound controls the mass of arbitrary disjoint bins.
In particular it applies to the last slot after conditioning on all
previous choices.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Entropy

namespace Chowla.Bins

/-- The bounds needed at one slot between the deterministic cutoffs. -/
structure Admissible (n : ℕ) (A Z : ℝ) (s : Slot) : Prop where
  lo : ∀ i, A ≤ (s.bin i).x
  hi : ∀ i, ∀ p ∈ (s.bin i).S, (p : ℝ) < Z
  narrow : ∀ i, ∀ p ∈ (s.bin i).S,
    (p : ℝ) ≤ (1 + 1 / (n : ℝ) ^ 2) * (s.bin i).x
  size : ∀ i, ((s.bin i).m : ℝ) ≤ (s.bin i).x
  cap : ∀ i, (s.bin i).cap ≤ 256 * (n : ℝ) ^ 2 * Real.log (s.bin i).x

theorem sum_log_primes_le {X : ℝ} (hX : 0 ≤ X) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hu : ∀ p ∈ S, (p : ℝ) ≤ X) :
    ∑ p ∈ S, Real.log p ≤ 2 * X := by
  have hs : S ⊆ Nat.primesLE ⌊X⌋₊ := fun p h => Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff hX).mpr (hu p h), hp p h⟩
  have hθ : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hs fun p h _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le)
    _ = Chebyshev.theta X := by
      rw [Chebyshev.theta_eq_theta_coe_floor X, Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ _ := (Chebyshev.theta_le_log4_mul_x hX).trans (mul_le_mul_of_nonneg_right hθ hX)

/-- Logarithmic cost of publishing all residues of a selected bin. -/
theorem log_modulus_le (b : Bin) : Real.log b.q ≤ 4 * b.x := by
  have hx := b.x_pos
  unfold Bin.q Erase.modulus
  rw [Nat.cast_prod, Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (b.hp p h).ne_zero)]
  exact (sum_log_primes_le (X := 2 * b.x) (by positivity) b.S b.hp b.hi).trans_eq (by ring)

/-- A multiplicative interval of width four allows for independent
rounding of the endpoints of the top prime range. -/
theorem mass_log_le (s : Slot) (I : Finset s.Label) {y : ℝ} (hy : 0 < y)
    (h : ∀ i ∈ I, y ≤ (s.bin i).x ∧ (s.bin i).x ≤ 4 * y) :
    ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x ≤ 16 := by
  let T := I.biUnion (fun i => (s.bin i).S)
  have hp (p : ℕ) (ht : p ∈ T) : p.Prime := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    exact (s.bin i).hp p hi
  have hu (p : ℕ) (ht : p ∈ T) : (p : ℝ) ≤ 8 * y := by
    obtain ⟨i, hi, hp⟩ := mem_biUnion.mp ht
    linarith only [(s.bin i).hi p hp, (h i hi).2]
  apply le_of_mul_le_mul_left _ hy
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ T, Real.log p := by
      unfold T
      rw [sum_biUnion (fun i _ j _ hij => s.disj i j hij)]
      refine sum_le_sum fun i hi => ?_
      let b := s.bin i
      calc
        _ ≤ b.x * (b.mass * Real.log b.x) :=
          mul_le_mul_of_nonneg_right (h i hi).1
            (mul_nonneg b.mass_pos.le (Real.log_nonneg b.hx))
        _ = ∑ _p ∈ b.S, Real.log b.x := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, Bin.mass, mul_div_cancel₀ _ b.x_pos.ne']
          rfl
        _ ≤ ∑ p ∈ b.S, Real.log p :=
          sum_le_sum fun p hp => Real.log_le_log b.x_pos (b.lo p hp)
    _ ≤ _ := (sum_log_primes_le (X := 8 * y) (by positivity) T hp hu).trans_eq (by ring)

theorem dyadic_mass_le (s : Slot) {y : ℝ} (hy : 1 < y) :
    (∑ i ∈ univ.filter (fun i => y ≤ (s.bin i).x ∧ (s.bin i).x < 2 * y),
      (s.bin i).mass) ≤ 16 / Real.log y := by
  have hy0 := zero_lt_one.trans hy
  let I := univ.filter (fun i => y ≤ (s.bin i).x ∧ (s.bin i).x < 2 * y)
  rw [le_div_iff₀ (Real.log_pos hy), sum_mul]
  refine le_trans ?_ (mass_log_le s I hy0 (fun i hi => ?_))
  · refine sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hy0 (mem_filter.mp hi).2.1)
      (s.bin i).mass_pos.le
  · obtain ⟨_, hu⟩ := (mem_filter.mp hi).2
    exact ⟨(mem_filter.mp hi).2.1, by linarith⟩

end Chowla.Bins
