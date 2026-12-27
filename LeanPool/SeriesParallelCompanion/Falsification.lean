/- Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SeriesParallelCompanion.Obstruction

/-!
# Series-parallel companion: falsification and identifiability

Original finite-core companion by Joe Bolle with Kai,
Apache-2.0.  Companion to Fierthraix's original proposal
"Cubic obstruction for power moments of series-parallel
resistance" (LeanPool issue #1542;
Fierthraix/series-parallel-power-means, Fierthraix's own
work): no code or theorem copied, the original theorem is
not reproved or claimed, and Fierthraix is credited as
original proposer throughout.

The limits are theorems, not caveats: moments do not
identify topology, resistance does not identify moments,
a plausible `m1 <= N^2 * R` bound is false with an explicit
counterexample, interval moment data falsify realizability
robustly, and fixed resistance is compatible with
arbitrarily large first moment in an explicit family.
-/

namespace LeanPool.SeriesParallelCompanion

public section

/-- Main result: non-identifiability in both directions.
Series and parallel joins of leaves `1, 2` have identical
moments of every order and identical leaf count but
resistances `3` and `2/3`; a leaf `2` and two series leaves
`1, 1` have the same resistance and first moment but
different second and third moments and counts; series
`1, 3` and series `2, 2` agree in resistance, count, and
first moment but differ in second moment and cubic defect. -/
theorem moments_and_resistance_do_not_identify : (∀ k : Nat, moment k (.series (.leaf 1) (.leaf 2))
          = moment k (.parallel (.leaf 1) (.leaf 2))) ∧ leafCount (.series (.leaf 1) (.leaf 2))
          = leafCount (.parallel (.leaf 1) (.leaf 2)) ∧ resistance (.series (.leaf 1) (.leaf 2)) = 3
      ∧ resistance (.parallel (.leaf 1) (.leaf 2)) = 2 / 3 ∧ resistance (.leaf 2)
          = resistance (.series (.leaf 1) (.leaf 1))
      ∧ m1 (.leaf 2) = m1 (.series (.leaf 1) (.leaf 1))
      ∧ m2 (.leaf 2) ≠ m2 (.series (.leaf 1) (.leaf 1))
      ∧ m3 (.leaf 2) ≠ m3 (.series (.leaf 1) (.leaf 1)) ∧ resistance (.series (.leaf 1) (.leaf 3))
          = resistance (.series (.leaf 2) (.leaf 2)) ∧ m2 (.series (.leaf 1) (.leaf 3))
          ≠ m2 (.series (.leaf 2) (.leaf 2)) ∧ cubicDefect (.series (.leaf 1) (.leaf 3))
          ≠ cubicDefect (.series (.leaf 2) (.leaf 2)) := by
  refine ⟨fun k => moment_series_eq_parallel k _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [leafCount_series, leafCount_parallel,
      leafCount_leaf, resistance_series, resistance_parallel,
      resistance_leaf, m1_two_leaf, m2_two_leaf, m1_leaf,
      m2_leaf, m3_leaf, cubicDefect, m3_two_leaf, par] <;>
    grind

/-- A plausible bound is false: `m1 <= N^2 * R` fails for
a leaf `1` in parallel with ten leaves `10`, where
`m1 = 101`, `N = 11`, and `R = 1/2`.  Structure, not just
count and leaf sum, controls resistance from below. -/
theorem m1_le_count_sq_mul_resistance_false : ¬ ∀ n : Network, Valid n →
        m1 n ≤ (leafCount n : Rat) * (leafCount n : Rat)
          * resistance n := by
  intro hbound
  have hvalid : Valid (.parallel (.leaf 1)
      (parallelChain 9 10)) := ⟨show (0 : Rat) < 1 by decide, valid_parallelChain (by decide) 9⟩
  have h := hbound _ hvalid
  simp only [m1_parallel, m1_leaf, m1_parallelChain, leafCount_parallel, leafCount_leaf,
    leafCount_parallelChain, resistance_parallel, resistance_leaf,
    resistance_parallelChain (show (0 : Rat) < 10 by decide), par] at h
  grind

/-- Interval falsification: if measured moments sit in
intervals with `L2^2 > U1 * U3`, no valid network realizes
them, however the exact values sit inside the intervals. -/
theorem interval_moment_falsification {n : Network} (h : Valid n) {L2 U1 U3 : Rat} (hL2 : 0 ≤ L2)
    (h2 : L2 ≤ m2 n) (h1 : m1 n ≤ U1) (h3 : m3 n ≤ U3)
    (_hU1 : 0 ≤ U1) (hbad : U1 * U3 < L2 * L2) : False := by
  have hcubic := cubic_obstruction h
  have hsq : L2 * L2 ≤ m2 n * m2 n := sq_le_sq_of_nonneg hL2 h2
  have hprod : m1 n * m3 n ≤ U1 * U3 := mul_le_mul_nonneg h1 h3
      (by have := m1_pos h; grind)
      (by have := m3_pos h; grind)
  grind

/-- Fixed resistance, unbounded first moment, as an
explicit family: `k + 1` leaves of `k + 1` in parallel
have resistance `1` and first moment `(k + 1)^2 >= k^2`.
Resistance alone bounds no moment. -/
theorem resistance_one_m1_unbounded_family (k : Nat) : ∃ n : Network, Valid n ∧ resistance n = 1
      ∧ (k : Rat) * (k : Rat) ≤ m1 n := by
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
    exact_mod_cast rfl
  have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := by
    exact_mod_cast Nat.succ_pos k
  refine ⟨parallelChain k ((k + 1 : Nat) : Rat), valid_parallelChain hpos k, ?_, ?_⟩
  · rw [resistance_parallelChain hpos]
    have hne : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
    grind
  · rw [m1_parallelChain]
    have hk : (0 : Rat) ≤ (k : Rat) := by
      exact_mod_cast Nat.zero_le k
    rw [hcast]; grind

/-- Fixed topology, unbounded defect, as an explicit
family: scaling two leaves `1, 2` by `k + 1` multiplies
the cubic defect `2` by `(k + 1)^4`. -/
theorem cubicDefect_unbounded_family (k : Nat) : ∃ n : Network, Valid n ∧ cubicDefect n
          = 2 * (((k + 1 : Nat) : Rat) ^ 4) := by
  have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := by
    exact_mod_cast Nat.succ_pos k
  have hvalid : Valid (.series (.leaf 1) (.leaf 2)) :=
    ⟨show (0 : Rat) < 1 by decide, show (0 : Rat) < 2 by decide⟩
  refine ⟨scale ((k + 1 : Nat) : Rat)
      (.series (.leaf 1) (.leaf 2)), valid_scale hpos hvalid, ?_⟩
  rw [cubicDefect_scale hpos hvalid]
  have hdef : cubicDefect (.series (.leaf 1) (.leaf 2)) = 2 := by
    have h := (two_leaf_obstruction_identity
      (r := 1) (s := 2) (by decide) (by decide)).2.1
    rw [h]; grind
  rw [hdef]; grind

/-- Vanishing defect does not mean one leaf, and positive
defect does not fix resistance: both directions are
witnessed explicitly. -/
theorem defect_zero_not_leaf : ∃ n : Network, Valid n ∧ cubicDefect n = 0
      ∧ leafCount n = 2 ∧ resistance n = 2 := by
  refine ⟨.series (.leaf 1) (.leaf 1), ⟨show (0 : Rat) < 1 by decide, show (0 : Rat) < 1 by decide⟩,
    ?_, by simp [leafCount_series, leafCount_leaf], ?_⟩
  · have h := (two_leaf_obstruction_identity
      (r := 1) (s := 1) (by decide) (by decide)).2.1
    rw [h]; grind
  · simp only [resistance_series, resistance_leaf]; grind

/-- Duality does not identify the network either: a
network and its dual can share resistance while differing
in moments, witnessed by two parallel leaves `2, 2`
(resistance `1`, self-dual resistance) against a leaf `1`. -/
theorem dual_resistance_not_identify : resistance (.parallel (.leaf 2) (.leaf 2))
        = resistance (.leaf 1) ∧ m2 (.parallel (.leaf 2) (.leaf 2)) ≠ m2 (.leaf 1)
      ∧ resistance (dual (.parallel (.leaf 2) (.leaf 2)))
          = resistance (.leaf 1) := by
  have hvalid : Valid (.parallel (.leaf 2) (.leaf 2)) :=
    ⟨show (0 : Rat) < 2 by decide, show (0 : Rat) < 2 by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [resistance_parallel, resistance_leaf, par]
    grind
  · simp only [m2_parallel, m2_leaf]; grind
  · rw [dual_resistance hvalid]
    simp only [resistance_parallel, resistance_leaf, par]
    grind

/-- Knowing the first moment alone does not determine the
second, even at fixed count and resistance: series `1, 3`
against series `2, 2`, restated as an existential. -/
theorem m1_not_determine_m2 : ∃ a b : Network, Valid a ∧ Valid b ∧ m1 a = m1 b
      ∧ leafCount a = leafCount b ∧ resistance a = resistance b ∧ m2 a ≠ m2 b := by
  refine ⟨.series (.leaf 1) (.leaf 3), .series (.leaf 2) (.leaf 2),
    ⟨show (0 : Rat) < 1 by decide, show (0 : Rat) < 3 by decide⟩,
    ⟨show (0 : Rat) < 2 by decide, show (0 : Rat) < 2 by decide⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [m1_two_leaf, m2_two_leaf, leafCount_series,
      leafCount_leaf, resistance_series, resistance_leaf] <;>
    grind

/-- Main result: capstone.  For every valid network,
resistance is positive and bounded by the leaf sum, its
reciprocal is bounded by total conductance, duality
inverts resistance, the moment inequalities and power-mean
step hold, and both defects are nonnegative.  Attainment,
sharpness, unrealizability, and non-identifiability are
the companion mains around this core. -/
theorem capstone_series_parallel_companion : ∀ {n : Network} (_h : Valid n), 0 < resistance n
        ∧ resistance n ≤ m1 n ∧ 1 / resistance n ≤ conductanceSum n
        ∧ resistance (dual n) = 1 / resistance n ∧ m1 n * m1 n ≤ (leafCount n : Rat) * m2 n
        ∧ m2 n * m2 n ≤ m1 n * m3 n ∧ m1 n * m1 n * m1 n
            ≤ (leafCount n : Rat) * (leafCount n : Rat) * m3 n ∧ 0 ≤ cubicDefect n
        ∧ 0 ≤ varianceDefect n := by
  intro n h
  exact ⟨resistance_pos h, resistance_le_m1 h, one_div_resistance_le_conductanceSum h,
    dual_resistance h, m1_sq_le_count_mul_m2 h, cubic_obstruction h, (power_mean_chain h).1,
    cubicDefect_nonneg h, varianceDefect_nonneg h⟩

end

end LeanPool.SeriesParallelCompanion
