/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Layers

/-!
Basic facts about chains (Section 3, "Chains"): path lengths and the direction of a chain.
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Real

open scoped Classical in
/-- The path length is additive. -/
theorem chainLength_add (x : ℕ → ℂ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    chainLength x i j + chainLength x j k = chainLength x i k := by
  unfold chainLength
  exact Finset.sum_Ico_consecutive _ hij hjk

open scoped Classical in
theorem chainLength_nonneg (x : ℕ → ℂ) (i j : ℕ) : 0 ≤ chainLength x i j :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

open scoped Classical in
/-- The path length of a sub-path is at most that of the path. -/
theorem chainLength_mono (x : ℕ → ℂ) {i i' j' j : ℕ} (h1 : i ≤ i') (h2 : i' ≤ j')
    (h3 : j' ≤ j) : chainLength x i' j' ≤ chainLength x i j := by
  have e1 := chainLength_add x h1 (h2.trans h3)
  have e2 := chainLength_add x h2 h3
  have := chainLength_nonneg x i i'
  have := chainLength_nonneg x j' j
  linarith

open scoped Classical in
/-- The distance between two points of a sequence is at most the length of the path
between them. -/
theorem dist_le_chainLength (x : ℕ → ℂ) {i j : ℕ} (h : i ≤ j) :
    dist (x i) (x j) ≤ chainLength x i j := by
  unfold chainLength
  exact dist_le_Ico_sum_dist x h

open scoped Classical in
/-- In a chain, every forward difference `x k - x i` (`i < k`) makes an angle at most `π/6`
with the direction `u` of the chain; quantitatively, its component along `u` is at least
`cos (π/6)` times the length of the path from `x i` to `x k`. -/
theorem IsChain.exists_dir {m : ℕ} {x : ℕ → ℂ} (hx : IsChain m x) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i k, i ≤ k → k < m →
      Real.cos (π / 6) * chainLength x i k ≤ inner ℝ u (x k - x i) := by
  obtain ⟨u, hu, hdir⟩ := hx.dir
  refine ⟨u, hu, fun i k hik hk => ?_⟩
  induction k, hik using Nat.le_induction with
  | base => simp [chainLength]
  | succ k hik ih =>
    have h1 := ih (Nat.lt_of_succ_lt hk)
    have h2 := hdir k hk
    have e : x (k + 1) - x i = (x k - x i) + (x (k + 1) - x k) := by ring
    have e2 : chainLength x i (k + 1) = chainLength x i k + dist (x k) (x (k + 1)) := by
      unfold chainLength
      rw [Finset.sum_Ico_succ_top hik]
    rw [e, inner_add_right, e2]
    linarith

end RareDistances
