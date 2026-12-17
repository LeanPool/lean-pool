/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Average
public import LeanPool.OrdinaryChowla.Bins.Atom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Weighted mixtures of top prime bands -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Entropy.Haar

variable {ι : Type*} [Fintype ι]

/-- The atom of a prime in the mixture of uniform prime bands. -/
def atom (w : ι → ℝ) (P : ι → ℕ) (p : ℕ) : ℝ :=
  ∑ i, w i * (𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0)

theorem atom_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (P : ι → ℕ) (p : ℕ) :
    0 ≤ atom w P p :=
  sum_nonneg fun i _ => mul_nonneg (hw i)
    (expect_nonneg fun q _ => by split <;> norm_num)

theorem atom_sum {T : Finset ℕ} (w : ι → ℝ) {P : ι → ℕ}
    (hT : ∀ i, primes (P i) ⊆ T) (f : ℕ → ℝ) :
    (∑ p : T, atom w P p.val * f p.val) = ∑ i, w i * (𝔼 q ∈ primes (P i), f q) := by
  rw [sum_coe_sort T (fun p => atom w P p * f p)]
  simp only [atom, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [expect_mul, ite_mul, one_mul, zero_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun q hq => ?_
  simp [hT i hq]

/-- Erasure of the top mark follows from a bound on mixture atoms. -/
theorem variance_bands {M : ℕ} [NeZero M] {P : ι → ℕ}
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hne : ∀ i, (primes (P i)).Nonempty)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {δ : ℝ} (hδ : ∀ p, atom w P p * p ≤ δ) :
    mean M (fun z => ((∑ i, w i * markMean (P i) 0 z) - 1) ^ 2) ≤ δ := by
  let T := univ.biUnion (fun i => primes (P i))
  have hT (i : ι) : primes (P i) ⊆ T := fun _ hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩
  have hsum : ∑ p : T, atom w P p.val = 1 := by
    simpa only [mul_one, expect_const (hne _), hn] using atom_sum w hT (fun _ => 1)
  have hp (p : ℕ) (h : p ∈ T) : Nat.Prime p := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact (mem_primes.mp hi).2
  have hdiv (p : ℕ) (h : p ∈ T) : p ∣ M := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact hd i p hi
  have he (z : ℕ) : ∑ i, w i * markMean (P i) 0 z =
      ∑ p : T, atom w P p.val * Erase.mark p.val z :=
    (atom_sum w hT (fun p => Erase.mark p z)).symm
  simp only [he]
  exact variance_primes M hp hdiv (fun p => atom_nonneg hw P p.val) hsum
    (fun p => hδ p.val)

/-- Earlier bins may affect the scale in an arbitrary way within the
stated factor-two window. -/
theorem variance_last {M : ℕ} [NeZero M] (s : Slot) (P : ι × s.Label → ℕ)
    (X : ι → ℝ) (hX : ∀ j, 1 ≤ X j)
    (hx : ∀ j i, (200 : ℝ) ^ 4 * 2 ≤ (s.bin i).x ∧ X j ≤ (s.bin i).x)
    (hP : ∀ j i, (P (j, i) : ℝ) ≤ X j * (s.bin i).x ∧
      X j * (s.bin i).x < 2 * (P (j, i) : ℝ))
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hne : ∀ i, (primes (P i)).Nonempty)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    mean M (fun z => ((∑ i, (w i.1 * s.prior i.2) * markMean (P i) 0 z) - 1) ^ 2)
      ≤ 512 / s.V := by
  refine variance_bands hd hne (fun i => mul_nonneg (hw i.1) (s.prior_nonneg i.2)) ?_ ?_
  · simp only [Fintype.sum_prod_type, ← mul_sum, s.prior_sum, mul_one, hn]
  intro p
  simp only [atom, Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  rw [sum_mul]
  apply le_trans _ (show (∑ j, w j * (512 / s.V)) ≤ 512 / s.V by rw [← sum_mul, hn, one_mul])
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Bins.top_prime_atom s (fun i => P (j, i)) (hX j) (hx j) (hP j) p) (hw j)

end Chowla.Entropy.Haar
