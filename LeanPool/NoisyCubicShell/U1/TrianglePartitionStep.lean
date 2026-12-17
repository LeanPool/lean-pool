/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TrianglePartitionPointwise

/-! # Triangle Partition Step -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

theorem sum_finite_pullback_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (g : β → ℝ) (k : ℕ) (hn : ∀ b, 0 ≤ g b)
    (hk : ∀ b, (univ.filter (fun a => f a = b)).card ≤ k) :
    ∑ a, g (f a) ≤ (k : ℝ) * ∑ b, g b :=
  by
  have hf := sum_fiberwise_of_maps_to (s := (univ : Finset α)) (t := (univ : Finset β))
    (g := f) (fun _ _ => mem_univ _) (fun a => g (f a))
  rw [← hf, mul_sum]
  refine sum_le_sum fun b _ => ?_
  have h :=
    sum_congr (s₁ := univ.filter (fun a => f a = b)) rfl
      (fun a ha => congrArg g (mem_filter.mp ha).2)
  rw [h, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk b) (hn b)

theorem childPair_fiber_le {M : ℕ} (ij : Fin 4 × Fin 4) (h : ij.1 ≠ ij.2)
    (q : Child M × Child M) :
    (univ.filter (fun P : Parent M => childPair P ij = q)).card ≤ 4 :=
  by
  rcases ij with ⟨i, j⟩
  rcases q with ⟨u, v⟩
  rcases lt_or_gt_of_ne h with hij | hji
  · simpa only [childPair, Prod.mk.injEq] using parity_pair_fiber_le_four M i j hij u v
  · simpa only [childPair, Prod.mk.injEq, and_comm] using
      parity_pair_fiber_le_four M j i hji v u

theorem all_pair_nonzero_sum (M : ℕ) (τ : ℝ) :
    ∑ q : Child M × Child M, weightNN τ q = trianglePartition M (2 * τ) ^ 2 :=
  by
  rw [Fintype.sum_prod_type, pow_two]
  simp only [weightNN, ← mul_sum, ← sum_mul, trianglePartition]

theorem pair_with_zero_sum (M : ℕ) (τ : ℝ) :
    ∑ q : Child M × Child M, weightZN τ q = trianglePartition M (3 * τ) := by
  classical
  rw [Fintype.sum_prod_type]
  have hf (u : Child M) :
    (∑ v : Child M, weightZN τ (u, v)) = if u = 0 then trianglePartition M (3 * τ) else 0 :=
    by by_cases h : u = 0 <;> simp [weightZN, trianglePartition, h]
  simp [hf]

theorem pair_both_zero_sum (M : ℕ) (τ : ℝ) :
    ∑ q : Child M × Child M, weightZZ τ q = Real.exp (-τ * ((2 * M + 4 : ℕ) : ℝ) / 16) := by
  classical
  rw [Fintype.sum_prod_type]
  have hf (u : Child M) :
    (∑ v : Child M, weightZZ τ (u, v)) =
      if u = 0 then Real.exp (-τ * ((2 * M + 4 : ℕ) : ℝ) / 16) else 0 :=
    by by_cases h : u = 0 <;> simp [weightZZ, h]
  simp [hf]

theorem complementaryPairs_card : complementaryPairs.card = 2 := by decide
theorem orderedPairs_card : orderedPairs.card = 12 := by decide
theorem increasingPairs_card : increasingPairs.card = 6 := by decide

theorem complementary_distinct (ij : Fin 4 × Fin 4) (h : ij ∈ complementaryPairs) :
    ij.1 ≠ ij.2 :=
  by
  simp only [complementaryPairs, mem_insert, mem_singleton] at h
  rcases h with h | h <;> simp [h]

/--
Exact finite partition recurrence, with constants improved by the four-element pair fibers.
The parent is still the manuscript's unpadded, open triangular code. -/
theorem parentPartition_step (M : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    (∑ P : Parent M, parentAtom τ P) ≤
      8 * trianglePartition M (2 * τ) ^ 2 + 48 * trianglePartition M (3 * τ) +
        24 * Real.exp (-τ * ((2 * M + 4 : ℕ) : ℝ) / 16) :=
  by
  have hp :=
    sum_le_sum (s := (univ : Finset (Parent M))) (fun P _ => parentAtom_majorized τ hτ P)
  simp only [sum_add_distrib] at hp
  rw [sum_comm (s := (univ : Finset (Parent M))) (t := complementaryPairs),
    sum_comm (s := (univ : Finset (Parent M))) (t := orderedPairs),
    sum_comm (s := (univ : Finset (Parent M))) (t := increasingPairs)] at hp
  refine hp.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · have h :
      (∑ ij ∈ complementaryPairs, ∑ P : Parent M, weightNN τ (childPair P ij)) ≤
        ∑ _ij ∈ complementaryPairs, 4 * trianglePartition M (2 * τ) ^ 2 :=
      by
      apply sum_le_sum
      intro p h
      have q :=
        sum_finite_pullback_le (fun P : Parent M => childPair P p) (weightNN τ) 4
          (weightNN_nonneg τ) (childPair_fiber_le p (complementary_distinct p h))
      rw [all_pair_nonzero_sum] at q
      exact q
    norm_num [complementaryPairs_card, nsmul_eq_mul, ← mul_assoc] at h
    exact h
  · have h :
      (∑ ij ∈ orderedPairs, ∑ P : Parent M, weightZN τ (childPair P ij)) ≤
        ∑ _ij ∈ orderedPairs, 4 * trianglePartition M (3 * τ) :=
      by
      apply sum_le_sum
      intro p h
      have hp' : p.1 ≠ p.2 := (mem_filter.mp h).2
      have q :=
        sum_finite_pullback_le (fun P : Parent M => childPair P p) (weightZN τ) 4
          (weightZN_nonneg τ) (childPair_fiber_le p hp')
      rw [pair_with_zero_sum] at q
      exact q
    norm_num [orderedPairs_card, nsmul_eq_mul, ← mul_assoc] at h
    exact h
  · have h :
      (∑ ij ∈ increasingPairs, ∑ P : Parent M, weightZZ τ (childPair P ij)) ≤
        ∑ _ij ∈ increasingPairs, 4 * Real.exp (-τ * ((2 * M + 4 : ℕ) : ℝ) / 16) :=
      by
      apply sum_le_sum
      intro p h
      have hp' : p.1 ≠ p.2 := ne_of_lt (mem_filter.mp h).2
      have q :=
        sum_finite_pullback_le (fun P : Parent M => childPair P p) (weightZZ τ) 4
          (weightZZ_nonneg τ) (childPair_fiber_le p hp')
      rw [pair_both_zero_sum] at q
      exact q
    norm_num [increasingPairs_card, nsmul_eq_mul, ← mul_assoc] at h ⊢
    exact h

end
end U1.OpenFace
