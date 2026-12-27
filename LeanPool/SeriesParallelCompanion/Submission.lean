/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.SeriesParallelCompanion.Basic
public import LeanPool.SeriesParallelCompanion.Network
public import LeanPool.SeriesParallelCompanion.Moments
public import LeanPool.SeriesParallelCompanion.Obstruction
public import LeanPool.SeriesParallelCompanion.Falsification

/-!
Companion to the original proposal by Fierthraix (LeanPool
issue #1542; Fierthraix/series-parallel-power-means, the
original proposer's own repository).  This file states the
companion's main results only; Fierthraix's original cubic
obstruction theorem is not claimed.  Authors of the
companion: Joe Bolle and Kai, Apache-2.0.
-/

open LeanPool.SeriesParallelCompanion

challenge_pair

theorem resistance_pos :
    ∀ {n : Network} (_h : Valid n), 0 < resistance n
    := LeanPool.SeriesParallelCompanion.resistance_pos

theorem resistance_le_m1 :
    ∀ {n : Network} (_h : Valid n), resistance n ≤ m1 n
    := LeanPool.SeriesParallelCompanion.resistance_le_m1

theorem one_div_resistance_le_conductanceSum :
    ∀ {n : Network} (_h : Valid n),
      1 / resistance n ≤ conductanceSum n
    := LeanPool.SeriesParallelCompanion.one_div_resistance_le_conductanceSum

theorem dual_resistance :
    ∀ {n : Network} (_h : Valid n),
      resistance (dual n) = 1 / resistance n
    := LeanPool.SeriesParallelCompanion.dual_resistance

theorem scale_resistance_moment :
    ∀ {c : Rat} (_hc : 0 < c) {n : Network} (_h : Valid n)
      (k : Nat),
      resistance (scale c n) = c * resistance n
        ∧ moment k (scale c n) = c ^ k * moment k n
    := LeanPool.SeriesParallelCompanion.scale_resistance_moment

theorem resistance_monotone_operations :
    ∀ {a a' b : Network} (_ha : Valid a) (_ha' : Valid a')
      (_hb : Valid b) (_h : resistance a ≤ resistance a'),
      resistance (.series a b) ≤ resistance (.series a' b)
        ∧ resistance (.parallel a b)
            ≤ resistance (.parallel a' b)
        ∧ resistance a < resistance (.series a b)
        ∧ resistance (.parallel a b) < resistance a
    := LeanPool.SeriesParallelCompanion.resistance_monotone_operations

theorem m1_sq_le_count_mul_m2 :
    ∀ {n : Network} (_h : Valid n),
      m1 n * m1 n ≤ (leafCount n : Rat) * m2 n
    := LeanPool.SeriesParallelCompanion.m1_sq_le_count_mul_m2

theorem moment_log_convex_cubic_obstruction :
    ∀ {n : Network} (_h : Valid n) (k : Nat),
      moment (k + 1) n * moment (k + 1) n
          ≤ moment k n * moment (k + 2) n
        ∧ m2 n * m2 n ≤ m1 n * m3 n
    := LeanPool.SeriesParallelCompanion.moment_log_convex_cubic_obstruction

theorem power_mean_chain :
    ∀ {n : Network} (_h : Valid n),
      m1 n * m1 n * m1 n
          ≤ (leafCount n : Rat) * (leafCount n : Rat) * m3 n
        ∧ m2 n * m2 n * m2 n
            ≤ (leafCount n : Rat) * (m3 n * m3 n)
    := LeanPool.SeriesParallelCompanion.power_mean_chain

theorem two_leaf_obstruction_identity :
    ∀ {r s : Rat} (_hr : 0 < r) (_hs : 0 < s),
      varianceDefect (.series (.leaf r) (.leaf s))
          = (r - s) * (r - s)
        ∧ cubicDefect (.series (.leaf r) (.leaf s))
            = r * s * ((r - s) * (r - s))
        ∧ (cubicDefect (.series (.leaf r) (.leaf s)) = 0
            ↔ r = s)
        ∧ (varianceDefect (.series (.leaf r) (.leaf s)) = 0
            ↔ r = s)
    := LeanPool.SeriesParallelCompanion.two_leaf_obstruction_identity

theorem equal_leaf_attainment :
    ∀ {k : Nat} {r : Rat} (_hr : 0 < r),
      Valid (seriesChain k r) ∧ Valid (parallelChain k r)
        ∧ cubicDefect (seriesChain k r) = 0
        ∧ cubicDefect (parallelChain k r) = 0
        ∧ varianceDefect (seriesChain k r) = 0
        ∧ m1 (seriesChain k r) * m1 (seriesChain k r)
            = (leafCount (seriesChain k r) : Rat)
              * m2 (seriesChain k r)
        ∧ resistance (seriesChain k r) = m1 (seriesChain k r)
        ∧ 1 / resistance (parallelChain k r)
            = conductanceSum (parallelChain k r)
    := LeanPool.SeriesParallelCompanion.equal_leaf_attainment

theorem sharp_resistance_bounds_attained :
    (∃ n : Network, Valid n ∧ resistance n = m1 n)
      ∧ (∃ n : Network,
          Valid n ∧ 1 / resistance n = conductanceSum n)
      ∧ (∀ {a b : Network} (_h : Valid (.parallel a b)),
          resistance (.parallel a b)
            < m1 (.parallel a b))
      ∧ (∀ {a b : Network} (_h : Valid (.series a b)),
          1 / resistance (.series a b)
            < conductanceSum (.series a b))
    := LeanPool.SeriesParallelCompanion.sharp_resistance_bounds_attained

theorem unrealizable_moment_triples :
    (¬ ∃ n : Network, Valid n ∧ m1 n = 2 ∧ m2 n = 3
        ∧ m3 n = 4)
      ∧ (¬ ∃ n : Network, Valid n ∧ m1 n = 1 ∧ m2 n = 2)
      ∧ (¬ ∃ n : Network, Valid n ∧ m1 n = 3 ∧ m2 n = 3
          ∧ m3 n = 2)
    := LeanPool.SeriesParallelCompanion.unrealizable_moment_triples

theorem moments_and_resistance_do_not_identify :
    (∀ k : Nat,
        moment k (.series (.leaf 1) (.leaf 2))
          = moment k (.parallel (.leaf 1) (.leaf 2)))
      ∧ leafCount (.series (.leaf 1) (.leaf 2))
          = leafCount (.parallel (.leaf 1) (.leaf 2))
      ∧ resistance (.series (.leaf 1) (.leaf 2)) = 3
      ∧ resistance (.parallel (.leaf 1) (.leaf 2)) = 2 / 3
      ∧ resistance (.leaf 2)
          = resistance (.series (.leaf 1) (.leaf 1))
      ∧ m1 (.leaf 2) = m1 (.series (.leaf 1) (.leaf 1))
      ∧ m2 (.leaf 2) ≠ m2 (.series (.leaf 1) (.leaf 1))
      ∧ m3 (.leaf 2) ≠ m3 (.series (.leaf 1) (.leaf 1))
      ∧ resistance (.series (.leaf 1) (.leaf 3))
          = resistance (.series (.leaf 2) (.leaf 2))
      ∧ m2 (.series (.leaf 1) (.leaf 3))
          ≠ m2 (.series (.leaf 2) (.leaf 2))
      ∧ cubicDefect (.series (.leaf 1) (.leaf 3))
          ≠ cubicDefect (.series (.leaf 2) (.leaf 2))
    := LeanPool.SeriesParallelCompanion.moments_and_resistance_do_not_identify

theorem capstone_series_parallel_companion :
    ∀ {n : Network} (_h : Valid n),
      0 < resistance n
        ∧ resistance n ≤ m1 n
        ∧ 1 / resistance n ≤ conductanceSum n
        ∧ resistance (dual n) = 1 / resistance n
        ∧ m1 n * m1 n ≤ (leafCount n : Rat) * m2 n
        ∧ m2 n * m2 n ≤ m1 n * m3 n
        ∧ m1 n * m1 n * m1 n
            ≤ (leafCount n : Rat) * (leafCount n : Rat) * m3 n
        ∧ 0 ≤ cubicDefect n
        ∧ 0 ≤ varianceDefect n
    := LeanPool.SeriesParallelCompanion.capstone_series_parallel_companion

