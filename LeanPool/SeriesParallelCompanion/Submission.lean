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
public import LeanPool.SeriesParallelCompanion.Independence

/-!
# Exercises on series-parallel circuits

This file states the results registered in the project card.
-/

open LeanPool.SeriesParallelCompanion

challenge_pair

public theorem resistance_pos :
    ∀ {n : Network} (_h : Valid n), 0 < resistance n
    := LeanPool.SeriesParallelCompanion.resistance_pos

public theorem resistance_le_m1 :
    ∀ {n : Network} (_h : Valid n), resistance n ≤ m1 n
    := LeanPool.SeriesParallelCompanion.resistance_le_m1

public theorem one_div_resistance_le_conductanceSum :
    ∀ {n : Network} (_h : Valid n),
      1 / resistance n ≤ conductanceSum n
    := LeanPool.SeriesParallelCompanion.one_div_resistance_le_conductanceSum

public theorem dual_resistance :
    ∀ {n : Network} (_h : Valid n),
      resistance (dual n) = 1 / resistance n
    := LeanPool.SeriesParallelCompanion.dual_resistance

public theorem scale_resistance_moment :
    ∀ {c : Rat} (_hc : 0 < c) {n : Network} (_h : Valid n)
      (k : Nat),
      resistance (scale c n) = c * resistance n
        ∧ moment k (scale c n) = c ^ k * moment k n
    := LeanPool.SeriesParallelCompanion.scale_resistance_moment

public theorem resistance_monotone_operations :
    ∀ {a a' b : Network} (_ha : Valid a) (_ha' : Valid a')
      (_hb : Valid b) (_h : resistance a ≤ resistance a'),
      resistance (.series a b) ≤ resistance (.series a' b)
        ∧ resistance (.parallel a b)
            ≤ resistance (.parallel a' b)
        ∧ resistance a < resistance (.series a b)
        ∧ resistance (.parallel a b) < resistance a
    := LeanPool.SeriesParallelCompanion.resistance_monotone_operations

public theorem m1_sq_le_count_mul_m2 :
    ∀ {n : Network} (_h : Valid n),
      m1 n * m1 n ≤ (leafCount n : Rat) * m2 n
    := LeanPool.SeriesParallelCompanion.m1_sq_le_count_mul_m2

public theorem moment_log_convex_with_cubic :
    ∀ {n : Network} (_h : Valid n) (k : Nat),
      moment (k + 1) n * moment (k + 1) n
          ≤ moment k n * moment (k + 2) n
        ∧ m2 n * m2 n ≤ m1 n * m3 n
    := LeanPool.SeriesParallelCompanion.moment_log_convex_with_cubic

public theorem power_mean_chain :
    ∀ {n : Network} (_h : Valid n),
      m1 n * m1 n * m1 n
          ≤ (leafCount n : Rat) * (leafCount n : Rat) * m3 n
        ∧ m2 n * m2 n * m2 n
            ≤ (leafCount n : Rat) * (m3 n * m3 n)
    := LeanPool.SeriesParallelCompanion.power_mean_chain

public theorem two_leaf_obstruction_identity :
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

public theorem equal_leaf_attainment :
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

public theorem sharp_resistance_bounds_attained :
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

public theorem unrealizable_moment_triples :
    (¬ ∃ n : Network, Valid n ∧ m1 n = 2 ∧ m2 n = 3
        ∧ m3 n = 4)
      ∧ (¬ ∃ n : Network, Valid n ∧ m1 n = 1 ∧ m2 n = 2)
      ∧ (¬ ∃ n : Network, Valid n ∧ m1 n = 3 ∧ m2 n = 3
          ∧ m3 n = 2)
    := LeanPool.SeriesParallelCompanion.unrealizable_moment_triples

public theorem moments_and_resistance_do_not_identify :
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

public theorem capstone_series_parallel_companion :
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


public theorem attachmentResistance_injective :
    Function.Injective (fun history => resistance (attachmentCircuit history))
    := LeanPool.SeriesParallelCompanion.attachmentResistance_injective

public theorem card_attachmentResistances :
    ∀ depth : Nat, (attachmentResistances depth).card = 2 ^ depth
    := LeanPool.SeriesParallelCompanion.card_attachmentResistances

public theorem card_attachmentResistances_gt :
    ∀ (depth threshold : Nat) (_h : threshold ≤ depth),
      ((attachmentResistances depth).filter (fun r => (threshold : Rat) < r)).card =
        2 ^ (depth - threshold)
    := LeanPool.SeriesParallelCompanion.card_attachmentResistances_gt

public theorem effective_resistance_representation_independence :
    (∀ {a a' b : Network} (_h : resistance a = resistance a'),
        resistance (.series a b) = resistance (.series a' b)
          ∧ resistance (.parallel a b)
            = resistance (.parallel a' b)
          ∧ resistance (.series b a)
            = resistance (.series b a')
          ∧ resistance (.parallel b a)
            = resistance (.parallel b a'))
      ∧ (∀ a b : Network,
          resistance (.series (.leaf (resistance a)) b)
            = resistance (.series a b)
            ∧ resistance (.parallel (.leaf (resistance a)) b)
              = resistance (.parallel a b))
      ∧ (∀ a b : Network,
          resistance (.series a b) = resistance (.series b a)
            ∧ resistance (.parallel a b)
              = resistance (.parallel b a))
      ∧ (∀ {a b c : Network} (_ha : Valid a) (_hb : Valid b)
            (_hc : Valid c),
          resistance (.series (.series a b) c)
              = resistance (.series a (.series b c))
            ∧ resistance (.parallel (.parallel a b) c)
              = resistance (.parallel a (.parallel b c)))
      ∧ (∀ n : Network, resistance (mirror n) = resistance n
          ∧ (∀ k : Nat, moment k (mirror n) = moment k n)
          ∧ leafCount (mirror n) = leafCount n
          ∧ mirror (mirror n) = n)
      ∧ (∀ {n : Network} (_h : Valid n),
          ∃ m : Network, Valid m ∧ leafCount m = 1
            ∧ resistance m = resistance n)
      ∧ (∃ a b : Network, Valid a ∧ Valid b
          ∧ resistance a = resistance b ∧ m2 a ≠ m2 b
          ∧ leafCount a ≠ leafCount b)
      ∧ (∃ a b : Network, Valid a ∧ Valid b
          ∧ (∀ k : Nat, moment k a = moment k b)
          ∧ resistance a ≠ resistance b)
    := LeanPool.SeriesParallelCompanion.effective_resistance_representation_independence

public theorem effective_resistance_scale_independence :
    ∀ {c : Rat} (_hc : 0 < c) {n : Network} (_h : Valid n),
      resistanceRatio (scale c n) = resistanceRatio n
        ∧ conductanceRatio (scale c n) = conductanceRatio n
        ∧ resistance (scale c n) * conductanceSum (scale c n)
          = resistance n * conductanceSum n
        ∧ cubicDefect (scale c n)
            / (m1 (scale c n) * m3 (scale c n))
          = cubicDefect n / (m1 n * m3 n)
        ∧ 0 < resistanceRatio n ∧ resistanceRatio n ≤ 1
        ∧ 0 < conductanceRatio n ∧ conductanceRatio n ≤ 1
        ∧ resistance (.leaf 1) ≠ resistance (scale 2 (.leaf 1))
    := LeanPool.SeriesParallelCompanion.effective_resistance_scale_independence

public theorem resistance_equality_attainment_characterization :
    (∀ {n : Network} (_h : Valid n),
        (resistance n = m1 n ↔ SeriesOnly n)
          ∧ (1 / resistance n = conductanceSum n
            ↔ ParallelOnly n)
          ∧ (¬ SeriesOnly n → resistance n < m1 n)
          ∧ (¬ ParallelOnly n
            → 1 / resistance n < conductanceSum n)
          ∧ (resistanceRatio n = 1 ↔ SeriesOnly n)
          ∧ (conductanceRatio n = 1 ↔ ParallelOnly n))
      ∧ (∀ {k : Nat} {r : Rat} (_hr : 0 < r),
          SeriesOnly (seriesChain k r)
            ∧ ParallelOnly (parallelChain k r)
            ∧ resistance (seriesChain k r)
              = m1 (seriesChain k r)
            ∧ 1 / resistance (parallelChain k r)
              = conductanceSum (parallelChain k r)
            ∧ resistanceRatio (seriesChain k r) = 1
            ∧ conductanceRatio (parallelChain k r) = 1)
    := LeanPool.SeriesParallelCompanion.resistance_equality_attainment_characterization
