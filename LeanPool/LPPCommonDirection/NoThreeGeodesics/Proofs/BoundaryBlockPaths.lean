/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.WeightEnvironment
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Axes
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PathTransport
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two row paths in each boundary block

Each block has a path that takes its north step first and a path that takes it last.
Concatenating the better paths bounds the last-passage time below by the sum of their rewards.
This supports Lemma A.1 of *Geodesics with a common direction in the planar corner growth
model*.
-/

@[expose] public section

open LPPDifferentiability
open scoped BigOperators

namespace LPP.NoThreeGeodesics

/-- The starting vertex of block `j` of width `m`, in Lemma A.1. -/
def blockStart (m j : ℕ) : Lattice := ((j * m : ℕ), j)

/-- The lower-row sum `X_j` in Lemma A.1, excluding the initial vertex. -/
noncomputable def blockWeight (ω : WeightEnvironment) (m j : ℕ) : ℝ :=
  ∑ i : Fin m, ω ((j * m + (i.val + 1) : ℕ), j)

/-- The upper-row sum `X'_j` in Lemma A.1, excluding the terminal vertex. -/
noncomputable def blockWeightPrime (ω : WeightEnvironment) (m j : ℕ) : ℝ :=
  ∑ i : Fin m, ω ((j * m + i.val : ℕ), (j + 1 : ℕ))

/-- The block path that takes its north step last, in Lemma A.1. -/
def northLastBlockPath (m j : ℕ) : Path (blockStart m j) (m, 1) :=
  horizontalFirst (blockStart m j) (m, 1)

/-- The block path that takes its north step first, in Lemma A.1. -/
def northFirstBlockPath (m j : ℕ) : Path (blockStart m j) (m, 1) :=
  (show (0, 1) + (m, 0) = (m, 1) by simp) ▸
    (horizontalFirst (blockStart m j) (0, 1)).concat
      (horizontalFirst (blockStart m j + ((0 : ℤ), (1 : ℤ))) (m, 0))

/-- The north-last path collects its start and `X_j`, in Lemma A.1. -/
theorem pathWeight_northLastBlockPath (ω : WeightEnvironment) (m j : ℕ) :
    pathWeight ω (northLastBlockPath m j) = ω (blockStart m j) + blockWeight ω m j := by
  -- Separate the initial vertex from the remaining lower-row vertices.
  unfold pathWeight northLastBlockPath
  rw [Fin.sum_univ_succ]
  congr 1
  · simp [horizontalFirst, blockStart]
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Prod.ext
    · simp only [horizontalFirst, blockStart, Fin.val_castSucc, Fin.val_succ,
        Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
    · simp [horizontalFirst, blockStart,
        Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt i.isLt)]

/-- The north-first path collects its start and `X'_j`, in Lemma A.1. -/
theorem pathWeight_northFirstBlockPath (ω : WeightEnvironment) (m j : ℕ) :
    pathWeight ω (northFirstBlockPath m j) =
      ω (blockStart m j) + blockWeightPrime ω m j := by
  -- Terminal exclusion makes the join contribute exactly once.
  unfold northFirstBlockPath
  rw [pathCast_weight ω (show (0, 1) + (m, 0) = (m, 1) by simp),
    pathWeight_concat, pathWeight_vertical, pathWeight_horizontal]
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, add_zero,
    blockStart, Prod.fst_add, Prod.snd_add]
  congr 1

/-- The better of the two row paths supplies the block reward in Lemma A.1. -/
noncomputable def blockReward (ω : WeightEnvironment) (m j : ℕ) : ℝ :=
  ω (blockStart m j) + max (blockWeight ω m j) (blockWeightPrime ω m j)

/-- Each block reward is bounded by its passage value, in Lemma A.1. -/
theorem blockReward_le_lastPassage (ω : WeightEnvironment) (m j : ℕ) :
    blockReward ω m j ≤ lastPassage ω (blockStart m j) (m, 1) := by
  -- Compare the two actual paths with the finite maximum.
  rw [blockReward, add_max]
  exact max_le
    (by rw [← pathWeight_northLastBlockPath]; exact pathWeight_le_lastPassage ω _)
    (by rw [← pathWeight_northFirstBlockPath]; exact pathWeight_le_lastPassage ω _)

/-- Concatenating the better row paths gives the lower bound in Lemma A.1. This holds for real
weights and includes zero width and zero blocks. -/
theorem sum_blockReward_le_lastPassage (ω : WeightEnvironment) (m n : ℕ) :
    (∑ j ∈ Finset.range n, blockReward ω m j) ≤ lastPassage ω 0 (n * m, n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Attach one more block at the endpoint of the preceding blocks.
    rw [Finset.sum_range_succ]
    have hcat : lastPassage ω 0 (n * m, n) +
        lastPassage ω (blockStart m n) (m, 1) ≤
        lastPassage ω 0 ((n * m, n) + (m, 1)) := by
      simpa only [blockStart, zero_add] using
        lastPassage_superadditive ω 0 (n * m, n) (m, 1)
    have h := (add_le_add ih (blockReward_le_lastPassage ω m n)).trans hcat
    simpa only [blockStart, zero_add, Prod.mk_add_mk, Nat.succ_mul] using h

end LPP.NoThreeGeodesics
