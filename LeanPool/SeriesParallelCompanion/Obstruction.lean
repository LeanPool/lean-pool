/- Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SeriesParallelCompanion.Moments

/-!
# Series-parallel companion: the cubic obstruction, finite form

Original finite-core companion by Joe Bolle with Kai,
Apache-2.0.  Companion to Fierthraix's original proposal
"Cubic obstruction for power moments of series-parallel
resistance" (LeanPool issue #1542;
Fierthraix/series-parallel-power-means, Fierthraix's own
work): no code or theorem copied, the original theorem is
not reproved or claimed, Fierthraix is credited as
original proposer throughout, and this finite defect
calculus is the companion's own.

The cubic defect `m1 * m3 - m2^2` and variance defect
`N * m2 - m1^2` are nonnegative for every valid network,
vanish on equal-leaf chains (attainment), have exact
two-leaf and three-leaf formulas with equality iff the
leaves agree, and obstruct moment triples that no network
realizes.
-/

namespace LeanPool.SeriesParallelCompanion

public section

/-- Cubic defect: slack in the cubic obstruction. -/
@[expose] def cubicDefect (n : Network) : Rat := m1 n * m3 n - m2 n * m2 n
/-- Variance defect: slack in `m1^2 <= N * m2`. -/
@[expose] def varianceDefect (n : Network) : Rat := (leafCount n : Rat) * m2 n - m1 n * m1 n

theorem cubicDefect_nonneg {n : Network} (h : Valid n) : 0 ≤ cubicDefect n := by
  unfold cubicDefect
  have h2 := cubic_obstruction h; grind
theorem varianceDefect_nonneg {n : Network} (h : Valid n) : 0 ≤ varianceDefect n := by
  unfold varianceDefect
  have h1 := m1_sq_le_count_mul_m2 h; grind
theorem cubicDefect_leaf (r : Rat) : cubicDefect (.leaf r) = 0 := by
  simp [cubicDefect, m1_leaf, m2_leaf, m3_leaf]; grind
theorem varianceDefect_leaf (r : Rat) : varianceDefect (.leaf r) = 0 := by
  simp [varianceDefect, m1_leaf, m2_leaf, leafCount_leaf]; grind

/-- The cross term a join adds to the cubic defect. -/
theorem cubic_cross_nonneg {a b : Network} (ha : Valid a) (hb : Valid b) :
    0 ≤ m1 a * m3 b + m3 a * m1 b - 2 * (m2 a * m2 b) := by
  have hcross := cauchy_cross (cubic_obstruction ha)
    (cubic_obstruction hb)
    (by have := m2_pos ha; grind) (by have := m2_pos hb; grind)
    (by have := m1_pos ha; grind) (by have := m3_pos ha; grind)
    (by have := m1_pos hb; grind) (by have := m3_pos hb; grind)
  grind

/-- Defect of a series join splits into branch defects
plus the nonnegative cross term: joining networks can only
grow the cubic defect beyond the sum of the parts. -/
theorem cubicDefect_series (a b : Network) :
    cubicDefect (.series a b) = cubicDefect a + cubicDefect b
      + (m1 a * m3 b + m3 a * m1 b - 2 * (m2 a * m2 b)) := by
  simp only [cubicDefect, m1_series, m2_series, m3_series]
  grind
theorem cubicDefect_parallel (a b : Network) : cubicDefect (.parallel a b)
      = cubicDefect (.series a b) := by
  simp only [cubicDefect, m1_parallel, m2_parallel, m3_parallel, m1_series, m2_series, m3_series]
theorem cubicDefect_series_ge {a b : Network} (ha : Valid a) (hb : Valid b) :
    cubicDefect a + cubicDefect b
      ≤ cubicDefect (.series a b) := by
  rw [cubicDefect_series]
  have hcross := cubic_cross_nonneg ha hb; grind
theorem cubicDefect_parallel_ge {a b : Network} (ha : Valid a) (hb : Valid b) :
    cubicDefect a + cubicDefect b
      ≤ cubicDefect (.parallel a b) := by
  rw [cubicDefect_parallel]
  exact cubicDefect_series_ge ha hb

/-- Main result: exact two-leaf defect identities.
For two leaves `r, s` the variance defect is `(r - s)^2`
and the cubic defect is `r * s * (r - s)^2`; each vanishes
iff the leaves agree.  This is the obstruction threshold
in attained, sharp form. -/
theorem two_leaf_obstruction_identity : ∀ {r s : Rat} (_hr : 0 < r) (_hs : 0 < s),
      varianceDefect (.series (.leaf r) (.leaf s))
          = (r - s) * (r - s) ∧ cubicDefect (.series (.leaf r) (.leaf s))
            = r * s * ((r - s) * (r - s)) ∧ (cubicDefect (.series (.leaf r) (.leaf s)) = 0
            ↔ r = s) ∧ (varianceDefect (.series (.leaf r) (.leaf s)) = 0
            ↔ r = s) := by
  intro r s hr hs
  have hv : varianceDefect (.series (.leaf r) (.leaf s))
      = (r - s) * (r - s) := by
    simp only [varianceDefect, m1_two_leaf, m2_two_leaf, leafCount_series, leafCount_leaf]
    grind
  have hc : cubicDefect (.series (.leaf r) (.leaf s))
      = r * s * ((r - s) * (r - s)) := by
    simp only [cubicDefect, m1_two_leaf, m2_two_leaf, m3_two_leaf]
    grind
  refine ⟨hv, hc, ?_, ?_⟩
  · rw [hc]
    constructor
    · intro h0
      by_cases hrs : r = s
      · exact hrs
      · exfalso
        have hpos : 0 < r * s * ((r - s) * (r - s)) := Rat.mul_pos (Rat.mul_pos hr hs)
            (sq_pos_of_ne (by grind))
        grind
    · intro hrs; rw [hrs]; grind
  · rw [hv]
    constructor
    · intro h0
      have := eq_zero_of_sq_eq_zero h0; grind
    · intro hrs; rw [hrs]; grind

/-- Three-leaf cubic defect is the sum of pairwise terms
`r_i * r_j * (r_i - r_j)^2`: the obstruction is exactly
leaf disagreement, weighted. -/
theorem three_leaf_cubicDefect (r s t : Rat) : cubicDefect (.series (.series (.leaf r) (.leaf s))
        (.leaf t))
      = r * s * ((r - s) * (r - s))
        + r * t * ((r - t) * (r - t))
        + s * t * ((s - t) * (s - t)) := by
  simp only [cubicDefect, m1_series, m2_series, m3_series, m1_leaf, m2_leaf, m3_leaf]
  grind

theorem dual_seriesChain (r : Rat) : ∀ k : Nat, dual (seriesChain k r) = parallelChain k (1 / r)
  | 0 => rfl
  | k + 1 => by
      have ih := dual_seriesChain r k
      simp only [seriesChain, parallelChain, dual_series, dual_leaf, ih]
theorem dual_parallelChain (r : Rat) : ∀ k : Nat, dual (parallelChain k r) = seriesChain k (1 / r)
  | 0 => rfl
  | k + 1 => by
      have ih := dual_parallelChain r k
      simp only [parallelChain, seriesChain, dual_parallel, dual_leaf, ih]

/-- Main result: equal-leaf chains attain every bound.
Both defects vanish, `m1^2 = N * m2`, the series chain
attains `R = m1`, and the parallel chain attains
`1 / R = conductanceSum`. -/
theorem equal_leaf_attainment : ∀ {k : Nat} {r : Rat} (_hr : 0 < r),
      Valid (seriesChain k r) ∧ Valid (parallelChain k r) ∧ cubicDefect (seriesChain k r) = 0
        ∧ cubicDefect (parallelChain k r) = 0 ∧ varianceDefect (seriesChain k r) = 0
        ∧ m1 (seriesChain k r) * m1 (seriesChain k r)
            = (leafCount (seriesChain k r) : Rat)
              * m2 (seriesChain k r) ∧ resistance (seriesChain k r) = m1 (seriesChain k r)
        ∧ 1 / resistance (parallelChain k r)
            = conductanceSum (parallelChain k r) := by
  intro k r hr
  have hcast : (0 : Rat) < ((k + 1 : Nat) : Rat) := by
    exact_mod_cast Nat.succ_pos k
  refine ⟨valid_seriesChain hr k, valid_parallelChain hr k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cubicDefect, m1_seriesChain, m2_seriesChain, m3_seriesChain]; grind
  · simp only [cubicDefect, m1_parallelChain, m2_parallelChain, m3_parallelChain]; grind
  · simp only [varianceDefect, leafCount_seriesChain, m1_seriesChain, m2_seriesChain]; grind
  · simp only [leafCount_seriesChain, m1_seriesChain, m2_seriesChain]; grind
  · rw [resistance_seriesChain, m1_seriesChain]
  · have hcond : conductanceSum (parallelChain k r)
        = ((k + 1 : Nat) : Rat) * (1 / r) := by
      unfold conductanceSum
      rw [dual_parallelChain]
      exact m1_seriesChain k (1 / r)
    rw [resistance_parallelChain hr, hcond]
    have h1 : r ≠ 0 := by grind
    have h2 : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
    grind

/-- Main result: the resistance and conductance bounds are
sharp and attained, and strict at the opposite top node:
a parallel top node never attains `R = m1`, a series top
node never attains the conductance bound. -/
theorem sharp_resistance_bounds_attained : (∃ n : Network, Valid n ∧ resistance n = m1 n)
      ∧ (∃ n : Network, Valid n ∧ 1 / resistance n = conductanceSum n)
      ∧ (∀ {a b : Network} (_h : Valid (.parallel a b)), resistance (.parallel a b)
            < m1 (.parallel a b)) ∧ (∀ {a b : Network} (_h : Valid (.series a b)),
          1 / resistance (.series a b)
            < conductanceSum (.series a b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨seriesChain 1 1, valid_seriesChain (by decide) 1,
      (equal_leaf_attainment (k := 1) (r := 1)
        (by decide)).2.2.2.2.2.2.1⟩
  · exact ⟨parallelChain 1 1, valid_parallelChain (by decide) 1,
      (equal_leaf_attainment (k := 1) (r := 1)
        (by decide)).2.2.2.2.2.2.2⟩
  · intro a b h; exact resistance_parallel_lt_m1 h
  · intro a b h; exact one_div_resistance_series_lt h

/-- Main result: unrealizable moment triples.  No valid
network has `(m1, m2, m3) = (2, 3, 4)` (cubic obstruction:
`9 > 8`), none has `(1, 2, _)` (`m2 <= m1^2`), and none
has `(3, 3, 2)` (`9 > 6`). -/
theorem unrealizable_moment_triples : (¬ ∃ n : Network, Valid n ∧ m1 n = 2 ∧ m2 n = 3 ∧ m3 n = 4)
      ∧ (¬ ∃ n : Network, Valid n ∧ m1 n = 1 ∧ m2 n = 2)
      ∧ (¬ ∃ n : Network, Valid n ∧ m1 n = 3 ∧ m2 n = 3 ∧ m3 n = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, h, hm1, hm2, hm3⟩
    have h2 := cubic_obstruction h
    rw [hm1, hm2, hm3] at h2; grind
  · rintro ⟨n, h, hm1, hm2⟩
    have h2 := m2_le_m1_sq h
    rw [hm1, hm2] at h2; grind
  · rintro ⟨n, h, hm1, hm2, hm3⟩
    have h2 := cubic_obstruction h
    rw [hm1, hm2, hm3] at h2; grind

/-- Boundary and interior of the obstruction are both
realized: a two-leaf network with vanishing defect, and
one with strictly positive defect. -/
theorem defect_boundary_and_interior : (∃ n : Network, Valid n ∧ cubicDefect n = 0
        ∧ leafCount n = 2) ∧ (∃ n : Network, Valid n ∧ 0 < cubicDefect n) := by
  constructor
  · refine ⟨.series (.leaf 1) (.leaf 1),
      ⟨show (0 : Rat) < 1 by decide, show (0 : Rat) < 1 by decide⟩,
      ?_, by simp [leafCount_series, leafCount_leaf]⟩
    have h := (two_leaf_obstruction_identity
      (r := 1) (s := 1) (by decide) (by decide)).2.1
    rw [h]; grind
  · refine ⟨.series (.leaf 1) (.leaf 2),
      ⟨show (0 : Rat) < 1 by decide, show (0 : Rat) < 2 by decide⟩, ?_⟩
    have h := (two_leaf_obstruction_identity
      (r := 1) (s := 2) (by decide) (by decide)).2.1
    rw [h]; grind

/-- Every square is a variance defect of a two-leaf
network: the defect range is exactly attained, not merely
bounded. -/
theorem varianceDefect_attains_square (t : Rat) :
    ∃ n : Network, Valid n ∧ varianceDefect n = t * t := by
  have hsq1 : 0 ≤ (t + 1) * (t + 1) := sq_nonneg _
  have hsq2 : 0 ≤ t * t := sq_nonneg _
  refine ⟨.series (.leaf (1 + t + t * t)) (.leaf (1 + t * t)),
    ⟨show (0 : Rat) < 1 + t + t * t by grind, show (0 : Rat) < 1 + t * t by grind⟩, ?_⟩
  have h := (two_leaf_obstruction_identity
    (r := 1 + t + t * t) (s := 1 + t * t)
    (by grind) (by grind)).1
  rw [h]; grind

/-- One leaf means no defect and full resistance: a
network of leaf count one is a leaf. -/
theorem eq_leaf_of_leafCount_one : ∀ {n : Network} (_h : leafCount n = 1),
      ∃ r : Rat, n = .leaf r ∧ cubicDefect n = 0 ∧ varianceDefect n = 0
  | .leaf r, _h =>
      ⟨r, rfl, cubicDefect_leaf r, varianceDefect_leaf r⟩
  | .series a b, h => by
      exfalso
      have ha := leafCount_pos a
      have hb := leafCount_pos b
      simp only [leafCount_series] at h; grind
  | .parallel a b, h => by
      exfalso
      have ha := leafCount_pos a
      have hb := leafCount_pos b
      simp only [leafCount_parallel] at h; grind

/-- The defect is at most the full cubic product, and the
obstruction ratio is at most one. -/
theorem cubicDefect_le {n : Network} (_h : Valid n) : cubicDefect n ≤ m1 n * m3 n := by
  unfold cubicDefect
  have hsq : 0 ≤ m2 n * m2 n := sq_nonneg _; grind
theorem obstruction_ratio_le_one {n : Network} (h : Valid n) :
    (m2 n * m2 n) / (m1 n * m3 n) ≤ 1 := by
  apply div_le_of_le_mul
    (Rat.mul_pos (m1_pos h) (m3_pos h))
  have h2 := cubic_obstruction h; grind

/-- Scaling scales the cubic defect by the fourth power
and the variance defect by the square: defect thresholds
are never absolute. -/
theorem cubicDefect_scale {c : Rat} (hc : 0 < c) {n : Network} (h : Valid n) :
    cubicDefect (scale c n) = c ^ 4 * cubicDefect n := by
  have h1 := (scale_resistance_moment hc h 1).2
  have h2 := (scale_resistance_moment hc h 2).2
  have h3 := (scale_resistance_moment hc h 3).2
  unfold cubicDefect m1 m2 m3 at *
  rw [h1, h2, h3]; grind
theorem varianceDefect_scale {c : Rat} (hc : 0 < c) {n : Network} (h : Valid n) :
    varianceDefect (scale c n) = c ^ 2 * varianceDefect n := by
  have h1 := (scale_resistance_moment hc h 1).2
  have h2 := (scale_resistance_moment hc h 2).2
  unfold varianceDefect m1 m2 at *
  rw [leafCount_scale, h1, h2]; grind

/-- The dual network has nonnegative cubic defect too:
conductance moments obey the same obstruction. -/
theorem cubicDefect_dual_nonneg {n : Network} (h : Valid n) : 0 ≤ cubicDefect (dual n) :=
  cubicDefect_nonneg (valid_dual h)

end

end LeanPool.SeriesParallelCompanion
