/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PentagonalNumberTheorem.Partition
public import LeanPool.PentagonalNumberTheorem.PowerSeries
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_pentagonalNumberTheorem_powerSeries.{u_1} :
    ∀ (R : Type u_1) [CommRing R] [Nontrivial R] [TopologicalSpace R]
      [IsTopologicalRing R] [T2Space R],
      Eq.{u_1 + 1} (α := PowerSeries R)
        (@tprod _ _ _ (PowerSeries.WithPiTopology.instTopologicalSpace R)
          (fun (n : ℕ) ↦ 1 - HPow.hPow (α := PowerSeries R) PowerSeries.X (n + 1))
          (SummationFilter.unconditional ℕ))
        (@tsum _ _ _ (PowerSeries.WithPiTopology.instTopologicalSpace R)
          (fun (k : ℕ) ↦
            (-1) ^ k *
              (HPow.hPow (α := PowerSeries R) PowerSeries.X (k * (3 * k + 1) / 2) -
                HPow.hPow (α := PowerSeries R) PowerSeries.X ((k + 1) * (3 * k + 2) / 2)))
          (SummationFilter.unconditional ℕ)) :=
  _root_.pentagonalNumberTheorem_powerSeries

public theorem problem_sum_partition :
    ∀ (n : ℕ),
      n ≠ 0 →
        ∑ k ∈ Nat.Partition.kSet (↑n : ℤ),
            (↑k.negOnePow : ℤ) *
              (↑(Fintype.card (n - (k * (3 * k - 1) / 2).toNat).Partition) : ℤ) =
          0 :=
  _root_.Nat.Partition.sum_partition
