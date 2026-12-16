/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith

/-! Rounding a unit-capacity circulation by the Birkhoff decomposition. -/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace FPPCurvature

private theorem flow_perm_entry {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    (i j : α) : σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply]

/-- A doubly stochastic matrix admits a permutation in its support whose cost is no greater
than the matrix cost. -/
theorem flow_exists_perm_le_cost {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M ∈ doublyStochastic ℝ α) (c : α → α → ℝ) :
    ∃ σ : Equiv.Perm α, (∀ i, 0 < M i (σ i)) ∧
      ∑ i, c i (σ i) ≤ ∑ i, ∑ j, M i j * c i j := by
  classical
  obtain ⟨w, hw, htotal, hmatrix⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hentry (i j : α) : M i j = ∑ σ, w σ * σ.permMatrix ℝ i j := by
    rw [← hmatrix]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsupport (σ : Equiv.Perm α) (hσ : 0 < w σ) (i : α) : 0 < M i (σ i) := by
    rw [hentry]
    calc
      0 < w σ * σ.permMatrix ℝ i (σ i) := by simpa [flow_perm_entry] using hσ
      _ ≤ _ := single_le_sum (f := fun τ => w τ * τ.permMatrix ℝ i (σ i)) (fun τ _ => by
        rw [flow_perm_entry]
        split <;> simp [hw]) (mem_univ σ)
  let score (σ : Equiv.Perm α) := ∑ i, c i (σ i)
  have heq : ∑ i, ∑ j, M i j * c i j = ∑ σ, w σ * score σ := by
    simp_rw [hentry, sum_mul]
    calc
      (∑ i, ∑ j, ∑ σ, w σ * σ.permMatrix ℝ i j * c i j) =
          ∑ i, ∑ σ, ∑ j, w σ * σ.permMatrix ℝ i j * c i j :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ σ, w σ * score σ := by
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => ?_
        simp only [score, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [mul_assoc, flow_perm_entry, ite_mul, one_mul, zero_mul, ← mul_sum,
          sum_ite_eq, mem_univ, ite_true]
  by_contra! h
  let bound := ∑ i, ∑ j, M i j * c i j
  have hzero : (∑ σ, w σ * (score σ - bound)) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← heq, ← sum_mul, htotal, one_mul, sub_self]
  have hex : ∃ σ, 0 < w σ := by
    by_contra! hn
    have hz : w = 0 := funext fun σ => le_antisymm (hn σ) (hw σ)
    simp [hz] at htotal
  obtain ⟨σ, hσ⟩ := hex
  have hpos : 0 < w σ * (score σ - bound) :=
    mul_pos hσ (sub_pos.mpr (h σ (hsupport σ hσ)))
  have hnonneg (τ : Equiv.Perm α) : 0 ≤ w τ * (score τ - bound) := by
    rcases (hw τ).eq_or_lt with hz | hp
    · simp [← hz]
    · exact (mul_pos hp (sub_pos.mpr (h τ (hsupport τ hp)))).le
  have hle := single_le_sum (fun τ _ => hnonneg τ) (mem_univ σ)
  linarith

/-- The diagonal fills any unused row and column capacity. -/
theorem flow_exists_perm_of_circulation {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) (c : α → α → ℝ) (allowed : α → α → Prop)
    (hM : ∀ i j, 0 ≤ M i j) (hbalance : ∀ i, ∑ j, M i j = ∑ j, M j i)
    (hcap : ∀ i, ∑ j, M i j ≤ 1) (hdiag : ∀ i, c i i = 0)
    (hallowed : ∀ i j, 0 < M i j → allowed i j)
    (hslack : ∀ i, ∑ j, M i j < 1 → allowed i i) :
    ∃ σ : Equiv.Perm α, (∀ i, allowed i (σ i)) ∧
      ∑ i, c i (σ i) ≤ ∑ i, ∑ j, M i j * c i j := by
  classical
  let N : Matrix α α ℝ := fun i j => M i j + if i = j then 1 - ∑ t, M i t else 0
  have hN : N ∈ doublyStochastic ℝ α := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => add_nonneg (hM i j) ?_, ?_, ?_⟩
    · split
      · exact sub_nonneg.mpr (hcap i)
      · exact le_rfl
    · intro i
      simp [N, sum_add_distrib]
    · intro j
      simp [N, sum_add_distrib, ← hbalance j]
  have hcost : ∑ i, ∑ j, N i j * c i j = ∑ i, ∑ j, M i j * c i j := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [hdiag]
    · simp [N, h]
  obtain ⟨σ, hσ, hc⟩ := flow_exists_perm_le_cost hN c
  rw [hcost] at hc
  refine ⟨σ, fun i => ?_, hc⟩
  have hp := hσ i
  by_cases hm : 0 < M i (σ i)
  · exact hallowed i _ hm
  · have hz := le_antisymm (le_of_not_gt hm) (hM i (σ i))
    have he : i = σ i := by
      by_contra hn
      simp [N, hz, hn] at hp
    have hs : ∑ t, M i t < 1 := by
      have hh : 0 < 1 - ∑ t, M i t := by
        simpa only [N, hz, ite_eq_left he, zero_add] using hp
      exact sub_pos.mp hh
    rw [← he]
    exact hslack i hs

end FPPCurvature
