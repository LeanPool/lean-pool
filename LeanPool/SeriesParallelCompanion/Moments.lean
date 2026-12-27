/- Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SeriesParallelCompanion.Network

/-!
# Series-parallel companion: power moments

Original finite-core companion by Joe Bolle with Kai,
Apache-2.0.  Companion to Fierthraix's original proposal
"Cubic obstruction for power moments of series-parallel
resistance" (LeanPool issue #1542;
Fierthraix/series-parallel-power-means, Fierthraix's own
work): no code or theorem copied, the original cubic
obstruction theorem is not reproved or claimed, and
Fierthraix is credited as original proposer throughout.

Here the moments are sums of leaf powers over the
inductive network type, and the cubic obstruction appears
in finite form: the moment sequence of every valid network
is log-convex, in particular `m2^2 <= m1 * m3`, with the
power-mean chain as a consequence.  All proofs are
structural induction through the Cauchy combination lemma.
-/

namespace LeanPool.SeriesParallelCompanion

public section

theorem m1_series (a b : Network) : m1 (.series a b) = m1 a + m1 b := rfl
theorem m1_parallel (a b : Network) : m1 (.parallel a b) = m1 a + m1 b := rfl
theorem m2_series (a b : Network) : m2 (.series a b) = m2 a + m2 b := rfl
theorem m2_parallel (a b : Network) : m2 (.parallel a b) = m2 a + m2 b := rfl
theorem m3_series (a b : Network) : m3 (.series a b) = m3 a + m3 b := rfl
theorem m3_parallel (a b : Network) : m3 (.parallel a b) = m3 a + m3 b := rfl
theorem conductanceSum_series (a b : Network) : conductanceSum (.series a b)
      = conductanceSum a + conductanceSum b := rfl
theorem conductanceSum_parallel (a b : Network) : conductanceSum (.parallel a b)
      = conductanceSum a + conductanceSum b := rfl
theorem conductanceSum_leaf (r : Rat) : conductanceSum (.leaf r) = 1 / r := by
  simp [conductanceSum, dual_leaf, moment_leaf]
theorem m1_leaf (r : Rat) : m1 (.leaf r) = r := by
  simp [m1, moment_leaf]
theorem m2_leaf (r : Rat) : m2 (.leaf r) = r * r := by
  simp [m2, moment_leaf, pow_two]
theorem m3_leaf (r : Rat) : m3 (.leaf r) = r * r * r := by
  simp [m3, moment_leaf, pow_three]

/-- Cast of a joined leaf count splits. -/
theorem leafCount_cast_series (a b : Network) : ((leafCount (.series a b) : Nat) : Rat)
      = (leafCount a : Rat) + (leafCount b : Rat) := by
  rw [leafCount_series]; exact_mod_cast rfl
theorem leafCount_cast_parallel (a b : Network) : ((leafCount (.parallel a b) : Nat) : Rat)
      = (leafCount a : Rat) + (leafCount b : Rat) := by
  rw [leafCount_parallel]; exact_mod_cast rfl

/-- Main result: the moment sequence of a valid network is
log-convex at every order, and in particular the cubic -/
theorem moment_log_convex_cubic_obstruction : ∀ {n : Network} (_h : Valid n) (k : Nat),
      moment (k + 1) n * moment (k + 1) n
          ≤ moment k n * moment (k + 2) n ∧ m2 n * m2 n ≤ m1 n * m3 n := by
  intro n
  induction n with
  | leaf r =>
      intro hr k
      have hr' : 0 < r := hr
      constructor
      · simp only [moment_leaf]
        have e1 : r ^ (k + 1) * r ^ (k + 1)
            = r ^ ((k + 1) + (k + 1)) := (pow_add_rat r (k + 1) (k + 1)).symm
        have e2 : r ^ k * r ^ (k + 2) = r ^ (k + (k + 2)) := (pow_add_rat r k (k + 2)).symm
        have e3 : (k + 1) + (k + 1) = k + (k + 2) := by grind
        rw [e1, e2, e3]; grind
      · simp only [m1_leaf, m2_leaf, m3_leaf]; grind
  | series a b iha ihb =>
      intro h k
      have ha := (iha h.1 k).1
      have hb := (ihb h.2 k).1
      constructor
      · simp only [moment_series]
        exact cauchy_combine ha hb
          (moment_nonneg _ h.1) (moment_nonneg _ h.2)
          (moment_nonneg _ h.1) (moment_nonneg _ h.1)
          (moment_nonneg _ h.2) (moment_nonneg _ h.2)
      · have ha2 := (iha h.1 1).2
        have hb2 := (ihb h.2 1).2
        simp only [m1_series, m2_series, m3_series]
        exact cauchy_combine ha2 hb2
          (by have := m2_pos h.1; grind)
          (by have := m2_pos h.2; grind)
          (by have := m1_pos h.1; grind)
          (by have := m3_pos h.1; grind)
          (by have := m1_pos h.2; grind)
          (by have := m3_pos h.2; grind)
  | parallel a b iha ihb =>
      intro h k
      have ha := (iha h.1 k).1
      have hb := (ihb h.2 k).1
      constructor
      · simp only [moment_parallel]
        exact cauchy_combine ha hb
          (moment_nonneg _ h.1) (moment_nonneg _ h.2)
          (moment_nonneg _ h.1) (moment_nonneg _ h.1)
          (moment_nonneg _ h.2) (moment_nonneg _ h.2)
      · have ha2 := (iha h.1 1).2
        have hb2 := (ihb h.2 1).2
        simp only [m1_parallel, m2_parallel, m3_parallel]
        exact cauchy_combine ha2 hb2
          (by have := m2_pos h.1; grind)
          (by have := m2_pos h.2; grind)
          (by have := m1_pos h.1; grind)
          (by have := m3_pos h.1; grind)
          (by have := m1_pos h.2; grind)
          (by have := m3_pos h.2; grind)

/-- The cubic obstruction alone, for direct use. -/
theorem cubic_obstruction {n : Network} (h : Valid n) : m2 n * m2 n ≤ m1 n * m3 n :=
  (moment_log_convex_cubic_obstruction h 1).2

/-- Log-convexity at a chosen order, for direct use. -/
theorem moment_log_convex {n : Network} (h : Valid n) (k : Nat) :
    moment (k + 1) n * moment (k + 1) n
      ≤ moment k n * moment (k + 2) n := (moment_log_convex_cubic_obstruction h k).1

/-- A moment squared is at most the leaf count times the
double-order moment: Cauchy against the counting measure. -/
theorem moment_sq_le_count_mul : ∀ {n : Network} (_h : Valid n) (k : Nat), moment k n * moment k n
        ≤ (leafCount n : Rat) * moment (k + k) n := by
  intro n
  induction n with
  | leaf r =>
      intro hr k
      have hr' : 0 < r := hr
      simp only [moment_leaf, leafCount_leaf]
      have e : r ^ k * r ^ k = r ^ (k + k) := (pow_add_rat r k k).symm
      rw [e]; grind
  | series a b iha ihb =>
      intro h k
      have ha := iha h.1 k
      have hb := ihb h.2 k
      simp only [moment_series, leafCount_cast_series]
      exact cauchy_combine ha hb
        (moment_nonneg _ h.1) (moment_nonneg _ h.2)
        (by have := leafCount_cast_pos a; grind)
        (moment_nonneg _ h.1)
        (by have := leafCount_cast_pos b; grind)
        (moment_nonneg _ h.2)
  | parallel a b iha ihb =>
      intro h k
      have ha := iha h.1 k
      have hb := ihb h.2 k
      simp only [moment_parallel, leafCount_cast_parallel]
      exact cauchy_combine ha hb
        (moment_nonneg _ h.1) (moment_nonneg _ h.2)
        (by have := leafCount_cast_pos a; grind)
        (moment_nonneg _ h.1)
        (by have := leafCount_cast_pos b; grind)
        (moment_nonneg _ h.2)

/-- Main result: `m1^2 <= N * m2`, the first power-mean
step, with equality for equal-leaf chains (later). -/
theorem m1_sq_le_count_mul_m2 : ∀ {n : Network} (_h : Valid n),
      m1 n * m1 n ≤ (leafCount n : Rat) * m2 n := by
  intro n h
  have key := moment_sq_le_count_mul h 1
  unfold m1 m2
  simpa using key

/-- Main result: the power-mean chain in polynomial form,
`m1^3 <= N^2 * m3` and `m2^3 <= N * m3^2`, derived from -/
theorem power_mean_chain : ∀ {n : Network} (_h : Valid n), m1 n * m1 n * m1 n
          ≤ (leafCount n : Rat) * (leafCount n : Rat) * m3 n ∧ m2 n * m2 n * m2 n
            ≤ (leafCount n : Rat) * (m3 n * m3 n) := by
  intro n h
  have h1 := m1_sq_le_count_mul_m2 h
  have h2 := cubic_obstruction h
  have hm1 := m1_pos h
  have hm2 := m2_pos h
  have hm3 := m3_pos h
  have hN := leafCount_cast_pos n
  constructor
  · have hsq : (m1 n * m1 n) * (m1 n * m1 n)
        ≤ ((leafCount n : Rat) * m2 n)
          * ((leafCount n : Rat) * m2 n) := mul_le_mul_nonneg h1 h1 (sq_nonneg _) (sq_nonneg _)
    have hscaled : (leafCount n : Rat) * (leafCount n : Rat)
          * (m2 n * m2 n)
        ≤ (leafCount n : Rat) * (leafCount n : Rat)
          * (m1 n * m3 n) := Rat.mul_le_mul_of_nonneg_left h2
        (Rat.mul_nonneg (by grind) (by grind))
    have key : (m1 n * m1 n * m1 n) * m1 n
        ≤ ((leafCount n : Rat) * (leafCount n : Rat)
          * m3 n) * m1 n := by grind
    exact le_of_mul_le_mul_pos hm1 key
  · have hsq : (m2 n * m2 n) * (m2 n * m2 n)
        ≤ (m1 n * m3 n) * (m1 n * m3 n) := mul_le_mul_nonneg h2 h2 (sq_nonneg _) (sq_nonneg _)
    have hscaled : (m3 n * m3 n) * (m1 n * m1 n)
        ≤ (m3 n * m3 n) * ((leafCount n : Rat) * m2 n) :=
      Rat.mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have key : (m2 n * m2 n * m2 n) * m2 n
        ≤ ((leafCount n : Rat) * (m3 n * m3 n)) * m2 n := by
      grind
    exact le_of_mul_le_mul_pos hm2 key

/-- The next moment is at most the first moment times the
current one: no leaf exceeds the total leaf sum. -/
theorem moment_succ_le_m1_mul : ∀ {n : Network} (_h : Valid n) (k : Nat),
      moment (k + 1) n ≤ m1 n * moment k n := by
  intro n
  induction n with
  | leaf r =>
      intro hr k
      have hr' : 0 < r := hr
      simp only [moment_leaf, m1_leaf]
      have e : r ^ (k + 1) = r * r ^ k := by
        rw [pow_add_rat r k 1, pow_one_eq]; grind
      rw [e]; grind
  | series a b iha ihb =>
      intro h k
      have ha := iha h.1 k
      have hb := ihb h.2 k
      have hc1 : 0 ≤ m1 a * moment k b := Rat.mul_nonneg (by have := m1_pos h.1; grind)
          (moment_nonneg _ h.2)
      have hc2 : 0 ≤ m1 b * moment k a := Rat.mul_nonneg (by have := m1_pos h.2; grind)
          (moment_nonneg _ h.1)
      simp only [moment_series, m1_series]
      grind
  | parallel a b iha ihb =>
      intro h k
      have ha := iha h.1 k
      have hb := ihb h.2 k
      have hc1 : 0 ≤ m1 a * moment k b := Rat.mul_nonneg (by have := m1_pos h.1; grind)
          (moment_nonneg _ h.2)
      have hc2 : 0 ≤ m1 b * moment k a := Rat.mul_nonneg (by have := m1_pos h.2; grind)
          (moment_nonneg _ h.1)
      simp only [moment_parallel, m1_parallel]
      grind

/-- `m2 <= m1^2`: the second moment never exceeds the
square of the leaf sum, equality only for one leaf. -/
theorem m2_le_m1_sq {n : Network} (h : Valid n) : m2 n ≤ m1 n * m1 n := by
  have key := moment_succ_le_m1_mul h 1
  unfold m2 m1 at *
  simpa using key

/-- `m3 <= m1 * m2`, the upper companion of the cubic
obstruction: realizable triples lie between the two. -/
theorem m3_le_m1_mul_m2 {n : Network} (h : Valid n) : m3 n ≤ m1 n * m2 n := by
  have key := moment_succ_le_m1_mul h 2
  unfold m3 m2 at *
  simpa using key

/-- `m3 <= m1^3` by chaining the two upper bounds. -/
theorem m3_le_m1_cube {n : Network} (h : Valid n) : m3 n ≤ m1 n * m1 n * m1 n := by
  have h1 := m3_le_m1_mul_m2 h
  have h2 := m2_le_m1_sq h
  have hm1 := m1_pos h
  have hscaled : m1 n * m2 n ≤ m1 n * (m1 n * m1 n) := Rat.mul_le_mul_of_nonneg_left h2 (by grind)
  grind

/-- Cauchy between leaves and conductances:
`N^2 <= m1 * conductanceSum`, equality for equal leaves. -/
theorem count_sq_le_m1_mul_conductanceSum : ∀ {n : Network} (_h : Valid n),
      (leafCount n : Rat) * (leafCount n : Rat)
        ≤ m1 n * conductanceSum n := by
  intro n
  induction n with
  | leaf r =>
      intro hr
      have hr' : 0 < r := hr
      simp only [leafCount_leaf, m1_leaf, conductanceSum_leaf]
      have e : r * (1 / r) = 1 := mul_one_div_cancel (by grind)
      grind
  | series a b iha ihb =>
      intro h
      have ha := iha h.1
      have hb := ihb h.2
      simp only [leafCount_cast_series, m1_series, conductanceSum_series]
      exact cauchy_combine ha hb
        (by have := leafCount_cast_pos a; grind)
        (by have := leafCount_cast_pos b; grind)
        (by have := m1_pos h.1; grind)
        (by have := conductanceSum_pos h.1; grind)
        (by have := m1_pos h.2; grind)
        (by have := conductanceSum_pos h.2; grind)
  | parallel a b iha ihb =>
      intro h
      have ha := iha h.1
      have hb := ihb h.2
      simp only [leafCount_cast_parallel, m1_parallel, conductanceSum_parallel]
      exact cauchy_combine ha hb
        (by have := leafCount_cast_pos a; grind)
        (by have := leafCount_cast_pos b; grind)
        (by have := m1_pos h.1; grind)
        (by have := conductanceSum_pos h.1; grind)
        (by have := m1_pos h.2; grind)
        (by have := conductanceSum_pos h.2; grind)

/-- Conductance moments are log-convex too, by applying
the moment theorem to the dual network. -/
theorem dual_moment_log_convex {n : Network} (h : Valid n) (k : Nat) :
    moment (k + 1) (dual n) * moment (k + 1) (dual n)
      ≤ moment k (dual n) * moment (k + 2) (dual n) := moment_log_convex (valid_dual h) k

/-- The mean-square bound in divided form:
`(m1 / N)^2 <= m2 / N`, stated without a square of a
quotient. -/
theorem mean_sq_le {n : Network} (h : Valid n) :
    (m1 n * m1 n) / ((leafCount n : Rat) * (leafCount n : Rat))
      ≤ m2 n / (leafCount n : Rat) := by
  have h1 := m1_sq_le_count_mul_m2 h
  have hN := leafCount_cast_pos n
  apply div_le_div_cross (Rat.mul_pos hN hN) hN
  have hscaled : (m1 n * m1 n) * (leafCount n : Rat)
      ≤ ((leafCount n : Rat) * m2 n) * (leafCount n : Rat) :=
    Rat.mul_le_mul_of_nonneg_right h1 (by grind)
  grind

/-- Adding a leaf in series strictly raises every moment. -/
theorem moment_series_leaf_gt {n : Network} (_h : Valid n) {r : Rat} (hr : 0 < r) (k : Nat) :
    moment k n < moment k (.series n (.leaf r)) := by
  simp only [moment_series, moment_leaf]
  have hpos := pow_pos hr k
  grind

/-- Moments commute across a join: branch order is
invisible to every moment. -/
theorem moment_series_comm (k : Nat) (a b : Network) :
    moment k (.series a b) = moment k (.series b a) := by
  simp only [moment_series]; grind
theorem moment_parallel_comm (k : Nat) (a b : Network) :
    moment k (.parallel a b) = moment k (.parallel b a) := by
  simp only [moment_parallel]; grind

/-- Chain moments in closed form for the first three
orders, both topologies. -/
theorem m1_seriesChain (j : Nat) (r : Rat) : m1 (seriesChain j r) = (j + 1 : Nat) * r := by
  unfold m1
  rw [moment_seriesChain 1 r j, pow_one_eq]
theorem m2_seriesChain (j : Nat) (r : Rat) : m2 (seriesChain j r) = (j + 1 : Nat) * (r * r) := by
  unfold m2
  rw [moment_seriesChain 2 r j, pow_two]
theorem m3_seriesChain (j : Nat) (r : Rat) :
    m3 (seriesChain j r) = (j + 1 : Nat) * (r * r * r) := by
  unfold m3
  rw [moment_seriesChain 3 r j, pow_three]
theorem m1_parallelChain (j : Nat) (r : Rat) : m1 (parallelChain j r) = (j + 1 : Nat) * r := by
  unfold m1
  rw [moment_parallelChain 1 r j, pow_one_eq]
theorem m2_parallelChain (j : Nat) (r : Rat) :
    m2 (parallelChain j r) = (j + 1 : Nat) * (r * r) := by
  unfold m2
  rw [moment_parallelChain 2 r j, pow_two]
theorem m3_parallelChain (j : Nat) (r : Rat) :
    m3 (parallelChain j r) = (j + 1 : Nat) * (r * r * r) := by
  unfold m3
  rw [moment_parallelChain 3 r j, pow_three]

/-- Two-leaf moments, the raw material of the exact defect
identities in the next module. -/
theorem m1_two_leaf (r s : Rat) : m1 (.series (.leaf r) (.leaf s)) = r + s := by
  simp [m1_series, m1_leaf]
theorem m2_two_leaf (r s : Rat) : m2 (.series (.leaf r) (.leaf s)) = r * r + s * s := by
  simp [m2_series, m2_leaf]
theorem m3_two_leaf (r s : Rat) : m3 (.series (.leaf r) (.leaf s)) = r * r * r + s * s * s := by
  simp [m3_series, m3_leaf]

end

end LeanPool.SeriesParallelCompanion
