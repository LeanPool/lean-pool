/- Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SeriesParallelCompanion.Basic

/-!
# Series-parallel companion: the inductive network model

Original finite-core companion by Joe Bolle with Kai (AI
assistant), directed by Joe Bolle, licensed Apache-2.0.
Companion to the original proposal by Fierthraix,
"Cubic obstruction for power moments of series-parallel
resistance" (LeanPool issue #1542; repository
Fierthraix/series-parallel-power-means, Fierthraix's own
work).  No code or theorem is copied from it, its cubic
obstruction theorem is not reproved or claimed, and
Fierthraix is credited as original proposer throughout.
Joe Bolle and Kai are authors of this companion only.

The specified model: a series-parallel network is an
inductive type with a leaf resistor, a series node, and a
parallel node, over the rationals.  Effective resistance,
leaf count, and power moments are defined by recursion on
that type, and the theorems are about the type, proved by
structural induction -- not formulas about arbitrary
rationals.  A network is valid when every leaf resistance
is positive.
-/

namespace LeanPool.SeriesParallelCompanion

public section

/-- A series-parallel network: a leaf resistor of rational
resistance, two networks in series, or two networks in -/
inductive Network where
  | leaf (r : Rat) : Network
  | series (a b : Network) : Network
  | parallel (a b : Network) : Network

/-- Validity: every leaf resistance is positive, by
recursion on the network. -/
@[expose] def Valid : Network → Prop
  | .leaf r => 0 < r
  | .series a b => Valid a ∧ Valid b
  | .parallel a b => Valid a ∧ Valid b

/-- Effective resistance by recursion: a leaf contributes
its resistance, series adds, parallel combines by `par`. -/
@[expose] def resistance : Network → Rat
  | .leaf r => r
  | .series a b => resistance a + resistance b
  | .parallel a b => par (resistance a) (resistance b)

/-- Number of leaf resistors, by recursion. -/
@[expose] def leafCount : Network → Nat
  | .leaf _ => 1
  | .series a b => leafCount a + leafCount b
  | .parallel a b => leafCount a + leafCount b

/-- The `k`-th power moment of the leaf resistances:
the sum of `r ^ k` over leaves, by recursion.  Series and -/
@[expose] def moment (k : Nat) : Network → Rat
  | .leaf r => r ^ k
  | .series a b => moment k a + moment k b
  | .parallel a b => moment k a + moment k b

/-- First moment: sum of leaf resistances. -/
@[expose] def m1 (n : Network) : Rat := moment 1 n

/-- Second moment: sum of squared leaf resistances. -/
@[expose] def m2 (n : Network) : Rat := moment 2 n

/-- Third moment: sum of cubed leaf resistances.  The
cubic obstruction of the companion is the relation among
`m1`, `m2`, and `m3` proved in the moments module. -/
@[expose] def m3 (n : Network) : Rat := moment 3 n

/-- The dual network: swap series and parallel nodes and
replace each leaf resistance by its reciprocal.  Duality
exchanges resistance with conductance. -/
@[expose] def dual : Network → Network
  | .leaf r => .leaf (1 / r)
  | .series a b => .parallel (dual a) (dual b)
  | .parallel a b => .series (dual a) (dual b)

/-- Total leaf conductance: sum of reciprocal leaf
resistances, the first moment of the dual. -/
@[expose] def conductanceSum (n : Network) : Rat := moment 1 (dual n)

/-- Scale every leaf resistance by a factor `c`, keeping
the topology. -/
@[expose] def scale (c : Rat) : Network → Network
  | .leaf r => .leaf (c * r)
  | .series a b => .series (scale c a) (scale c b)
  | .parallel a b => .parallel (scale c a) (scale c b)

/-- A chain of `k + 1` equal resistors `r` in series: an
attainment witness for the resistance bound `R <= m1` and
for vanishing moment defects. -/
@[expose] def seriesChain : Nat → Rat → Network
  | 0, r => .leaf r
  | k + 1, r => .series (seriesChain k r) (.leaf r)

/-- A chain of `k + 1` equal resistors `r` in parallel: an
attainment witness for the conductance bound. -/
@[expose] def parallelChain : Nat → Rat → Network
  | 0, r => .leaf r
  | k + 1, r => .parallel (parallelChain k r) (.leaf r)

/-! ## Unfolding lemmas -/

theorem valid_leaf {r : Rat} : Valid (.leaf r) ↔ 0 < r := Iff.rfl

theorem valid_series {a b : Network} : Valid (.series a b) ↔ Valid a ∧ Valid b := Iff.rfl

theorem valid_parallel {a b : Network} : Valid (.parallel a b) ↔ Valid a ∧ Valid b := Iff.rfl

theorem resistance_leaf (r : Rat) : resistance (.leaf r) = r := rfl

theorem resistance_series (a b : Network) : resistance (.series a b)
      = resistance a + resistance b := rfl

theorem resistance_parallel (a b : Network) : resistance (.parallel a b)
      = par (resistance a) (resistance b) := rfl

theorem leafCount_leaf (r : Rat) : leafCount (.leaf r) = 1 := rfl

theorem leafCount_series (a b : Network) : leafCount (.series a b)
      = leafCount a + leafCount b := rfl

theorem leafCount_parallel (a b : Network) : leafCount (.parallel a b)
      = leafCount a + leafCount b := rfl

theorem moment_leaf (k : Nat) (r : Rat) : moment k (.leaf r) = r ^ k := rfl

theorem moment_series (k : Nat) (a b : Network) :
    moment k (.series a b) = moment k a + moment k b := rfl

theorem moment_parallel (k : Nat) (a b : Network) :
    moment k (.parallel a b) = moment k a + moment k b := rfl

/-- Moments cannot see topology at a single node: series
and parallel joins of the same branches have identical
moments of every order. -/
theorem moment_series_eq_parallel (k : Nat) (a b : Network) :
    moment k (.series a b) = moment k (.parallel a b) := rfl

theorem dual_leaf (r : Rat) : dual (.leaf r) = .leaf (1 / r) := rfl

theorem dual_series (a b : Network) : dual (.series a b) = .parallel (dual a) (dual b) := rfl

theorem dual_parallel (a b : Network) : dual (.parallel a b) = .series (dual a) (dual b) := rfl

theorem scale_leaf (c r : Rat) : scale c (.leaf r) = .leaf (c * r) := rfl

theorem scale_series (c : Rat) (a b : Network) : scale c (.series a b)
      = .series (scale c a) (scale c b) := rfl

theorem scale_parallel (c : Rat) (a b : Network) : scale c (.parallel a b)
      = .parallel (scale c a) (scale c b) := rfl

/-! ## Positivity and count -/

/-- Main result: the effective resistance of a valid
network is positive, by structural induction.  Every
division in the package is licensed by this. -/
theorem resistance_pos : ∀ {n : Network} (_h : Valid n), 0 < resistance n
  | .leaf r, h => h
  | .series a b, h => by
      have ha := resistance_pos h.1
      have hb := resistance_pos h.2
      simp only [resistance_series]
      grind
  | .parallel a b, h => by
      have ha := resistance_pos h.1
      have hb := resistance_pos h.2
      simp only [resistance_parallel]
      exact par_pos ha hb

/-- A valid network has nonzero resistance. -/
theorem resistance_ne_zero {n : Network} (h : Valid n) : resistance n ≠ 0 := by
  have hpos := resistance_pos h
  grind

/-- Every network has at least one leaf. -/
theorem leafCount_pos : ∀ n : Network, 0 < leafCount n
  | .leaf _ => by simp [leafCount_leaf]
  | .series a b => by
      have ha := leafCount_pos a
      simp only [leafCount_series]
      grind
  | .parallel a b => by
      have ha := leafCount_pos a
      simp only [leafCount_parallel]
      grind

/-- The leaf count as a positive rational, the `N` of the
power-mean inequalities. -/
theorem leafCount_cast_pos (n : Network) : 0 < (leafCount n : Rat) := by
  exact_mod_cast leafCount_pos n

/-- Every moment of a valid network is positive: each leaf
contributes a positive power. -/
theorem moment_pos (k : Nat) : ∀ {n : Network} (_h : Valid n), 0 < moment k n
  | .leaf r, h => pow_pos h k
  | .series a b, h => by
      have ha := moment_pos k h.1
      have hb := moment_pos k h.2
      simp only [moment_series]
      grind
  | .parallel a b, h => by
      have ha := moment_pos k h.1
      have hb := moment_pos k h.2
      simp only [moment_parallel]
      grind

/-- Non-strict form of `moment_pos`. -/
theorem moment_nonneg (k : Nat) {n : Network} (h : Valid n) : 0 ≤ moment k n := by
  have hpos := moment_pos k h
  grind

theorem m1_pos {n : Network} (h : Valid n) : 0 < m1 n := moment_pos 1 h

theorem m2_pos {n : Network} (h : Valid n) : 0 < m2 n := moment_pos 2 h

theorem m3_pos {n : Network} (h : Valid n) : 0 < m3 n := moment_pos 3 h

/-- The zeroth moment counts leaves. -/
theorem moment_zero_eq_count : ∀ n : Network, moment 0 n = (leafCount n : Rat)
  | .leaf r => by simp [moment_leaf, leafCount_leaf]
  | .series a b => by
      have ha := moment_zero_eq_count a
      have hb := moment_zero_eq_count b
      simp only [moment_series, leafCount_series]
      grind
  | .parallel a b => by
      have ha := moment_zero_eq_count a
      have hb := moment_zero_eq_count b
      simp only [moment_parallel, leafCount_parallel]
      grind

/-! ## Duality and scaling -/

/-- The dual of a valid network is valid: reciprocals of
positive leaf resistances are positive. -/
theorem valid_dual : ∀ {n : Network} (_h : Valid n), Valid (dual n)
  | .leaf _r, h => one_div_pos h
  | .series _a _b, h =>
      ⟨valid_dual h.1, valid_dual h.2⟩
  | .parallel _a _b, h =>
      ⟨valid_dual h.1, valid_dual h.2⟩

/-- Total conductance of a valid network is positive. -/
theorem conductanceSum_pos {n : Network} (h : Valid n) : 0 < conductanceSum n :=
  moment_pos 1 (valid_dual h)

/-- Duality is an involution on valid networks. -/
theorem dual_dual : ∀ {n : Network} (_h : Valid n), dual (dual n) = n
  | .leaf r, h => by
      have hr : 0 < r := h
      simp only [dual_leaf]
      rw [one_div_one_div (by grind : r ≠ 0)]
  | .series a b, h => by
      simp only [dual_series, dual_parallel, dual_dual h.1, dual_dual h.2]
  | .parallel a b, h => by
      simp only [dual_parallel, dual_series, dual_dual h.1, dual_dual h.2]

/-- Main result: duality exchanges resistance with
conductance, `R (dual n) = 1 / R n`, by structural
induction using `one_div_par` at series nodes. -/
theorem dual_resistance : ∀ {n : Network} (_h : Valid n), resistance (dual n) = 1 / resistance n
  | .leaf r, _h => rfl
  | .series a b, h => by
      have ha := resistance_pos h.1
      have hb := resistance_pos h.2
      simp only [dual_series, resistance_parallel, resistance_series, dual_resistance h.1,
        dual_resistance h.2]
      rw [par_comm]
      unfold par
      have h1 : resistance a ≠ 0 := by grind
      have h2 : resistance b ≠ 0 := by grind
      have h3 : resistance a + resistance b ≠ 0 := by grind
      grind
  | .parallel a b, h => by
      have ha := resistance_pos h.1
      have hb := resistance_pos h.2
      simp only [dual_parallel, resistance_series, resistance_parallel, dual_resistance h.1,
        dual_resistance h.2]
      exact (one_div_par ha hb).symm

/-- Conductance of the dual is the first moment of the
original: duality swaps the two sums. -/
theorem conductanceSum_dual {n : Network} (h : Valid n) : conductanceSum (dual n) = m1 n := by
  unfold conductanceSum m1
  rw [dual_dual h]

/-- Duality preserves leaf count. -/
theorem leafCount_dual : ∀ n : Network, leafCount (dual n) = leafCount n
  | .leaf _ => rfl
  | .series a b => by
      have ha := leafCount_dual a
      have hb := leafCount_dual b
      simp only [dual_series, leafCount_parallel, leafCount_series, ha, hb]
  | .parallel a b => by
      have ha := leafCount_dual a
      have hb := leafCount_dual b
      simp only [dual_parallel, leafCount_series, leafCount_parallel, ha, hb]

/-- Scaling by a positive factor preserves validity. -/
theorem valid_scale {c : Rat} (hc : 0 < c) : ∀ {n : Network} (_h : Valid n), Valid (scale c n)
  | .leaf _r, h => Rat.mul_pos hc h
  | .series _a _b, h =>
      ⟨valid_scale hc h.1, valid_scale hc h.2⟩
  | .parallel _a _b, h =>
      ⟨valid_scale hc h.1, valid_scale hc h.2⟩

/-- Scaling preserves leaf count. -/
theorem leafCount_scale (c : Rat) : ∀ n : Network, leafCount (scale c n) = leafCount n
  | .leaf _ => rfl
  | .series a b => by
      have ha := leafCount_scale c a
      have hb := leafCount_scale c b
      simp only [scale_series, leafCount_series, ha, hb]
  | .parallel a b => by
      have ha := leafCount_scale c a
      have hb := leafCount_scale c b
      simp only [scale_parallel, leafCount_parallel, ha, hb]

/-- Main result: scaling every leaf by a positive factor
scales resistance by that factor and the `k`-th moment by -/
theorem scale_resistance_moment : ∀ {c : Rat} (_hc : 0 < c) {n : Network} (_h : Valid n) (k : Nat),
      resistance (scale c n) = c * resistance n ∧ moment k (scale c n) = c ^ k * moment k n := by
  intro c hc n
  induction n with
  | leaf r =>
      intro _h k
      constructor
      · rfl
      · simp only [scale_leaf, moment_leaf, pow_mul_rat]
  | series a b iha ihb =>
      intro h k
      have ha := iha h.1 k
      have hb := ihb h.2 k
      constructor
      · simp only [scale_series, resistance_series, ha.1, hb.1]
        grind
      · simp only [scale_series, moment_series, ha.2, hb.2]
        grind
  | parallel a b iha ihb =>
      intro h k
      have ha := iha h.1 k
      have hb := ihb h.2 k
      have hra := resistance_pos h.1
      have hrb := resistance_pos h.2
      constructor
      · simp only [scale_parallel, resistance_parallel, ha.1, hb.1]
        exact par_scale (by grind) (by grind) (by grind)
          (by grind)
      · simp only [scale_parallel, moment_parallel, ha.2, hb.2]
        grind

/-- Scaling commutes with duality up to reciprocal factor,
at the level of resistance. -/
theorem resistance_scale_dual {c : Rat} (hc : 0 < c) {n : Network} (h : Valid n) :
    resistance (dual (scale c n))
      = (1 / c) * (1 / resistance n) := by
  rw [dual_resistance (valid_scale hc h), (scale_resistance_moment hc h 0).1]
  have h1 : c ≠ 0 := by grind
  have h2 : resistance n ≠ 0 := resistance_ne_zero h
  grind

/-! ## Monotonicity under network operations -/

/-- A series node strictly exceeds each branch. -/
theorem resistance_series_gt_left {a b : Network} (h : Valid (.series a b)) :
    resistance a < resistance (.series a b) := by
  have hb := resistance_pos h.2
  simp only [resistance_series]
  grind

theorem resistance_series_gt_right {a b : Network} (h : Valid (.series a b)) :
    resistance b < resistance (.series a b) := by
  have ha := resistance_pos h.1
  simp only [resistance_series]
  grind

/-- A parallel node is strictly below each branch. -/
theorem resistance_parallel_lt_left {a b : Network} (h : Valid (.parallel a b)) :
    resistance (.parallel a b) < resistance a := by
  simp only [resistance_parallel]
  exact par_lt_left (resistance_pos h.1) (resistance_pos h.2)

theorem resistance_parallel_lt_right {a b : Network} (h : Valid (.parallel a b)) :
    resistance (.parallel a b) < resistance b := by
  simp only [resistance_parallel]
  exact par_lt_right (resistance_pos h.1) (resistance_pos h.2)

/-- Series and parallel joins commute at the level of
resistance, though not as networks. -/
theorem resistance_series_comm (a b : Network) :
    resistance (.series a b) = resistance (.series b a) := by
  simp only [resistance_series]; grind

theorem resistance_parallel_comm (a b : Network) : resistance (.parallel a b)
      = resistance (.parallel b a) := by
  simp only [resistance_parallel, par_comm]

/-- Series joins associate at the level of resistance. -/
theorem resistance_series_assoc (a b c : Network) : resistance (.series (.series a b) c)
      = resistance (.series a (.series b c)) := by
  simp only [resistance_series]; grind

/-- Parallel joins associate at the level of resistance
for valid branches. -/
theorem resistance_parallel_assoc {a b c : Network} (ha : Valid a) (hb : Valid b) (hc : Valid c) :
    resistance (.parallel (.parallel a b) c)
      = resistance (.parallel a (.parallel b c)) := by
  simp only [resistance_parallel]
  exact par_assoc (resistance_pos ha) (resistance_pos hb)
    (resistance_pos hc)

/-- Main result: resistance is monotone under the network
operations.  Replacing a branch by one of larger resistance -/
theorem resistance_monotone_operations : ∀ {a a' b : Network} (_ha : Valid a) (_ha' : Valid a')
      (_hb : Valid b) (_h : resistance a ≤ resistance a'),
      resistance (.series a b) ≤ resistance (.series a' b) ∧ resistance (.parallel a b)
            ≤ resistance (.parallel a' b) ∧ resistance a < resistance (.series a b)
        ∧ resistance (.parallel a b) < resistance a := by
  intro a a' b ha ha' hb h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [resistance_series]; grind
  · simp only [resistance_parallel]
    exact par_mono_left (resistance_pos ha)
      (resistance_pos ha') (resistance_pos hb) h
  · exact resistance_series_gt_left ⟨ha, hb⟩
  · exact resistance_parallel_lt_left ⟨ha, hb⟩

/-- Strict parallel monotonicity: a strictly larger branch
gives a strictly larger parallel join. -/
theorem resistance_parallel_strict_mono {a a' b : Network}
    (ha : Valid a) (ha' : Valid a') (hb : Valid b)
    (h : resistance a < resistance a') :
    resistance (.parallel a b)
      < resistance (.parallel a' b) := by
  simp only [resistance_parallel]
  exact par_lt_par_left (resistance_pos ha)
    (resistance_pos ha') (resistance_pos hb) h

/-! ## Resistance against the first moments -/

/-- Main result: effective resistance never exceeds the
sum of leaf resistances, `R n <= m1 n`, by structural -/
theorem resistance_le_m1 : ∀ {n : Network} (_h : Valid n), resistance n ≤ m1 n
  | .leaf r, _h => by
      simp only [resistance_leaf, m1, moment_leaf, pow_one_eq]
      grind
  | .series a b, h => by
      have ha := resistance_le_m1 h.1
      have hb := resistance_le_m1 h.2
      simp only [resistance_series, m1, moment_series]
      unfold m1 at ha hb
      grind
  | .parallel a b, h => by
      have ha := resistance_le_m1 h.1
      have hlt := resistance_parallel_lt_left h
      have hm := m1_pos h.2
      simp only [m1, moment_parallel]
      unfold m1 at ha hm
      grind

/-- Main result: total conductance bounds the reciprocal
resistance, `1 / R n <= conductanceSum n`, the dual form
of `resistance_le_m1`.  Attained by parallel chains. -/
theorem one_div_resistance_le_conductanceSum : ∀ {n : Network} (_h : Valid n),
      1 / resistance n ≤ conductanceSum n := by
  intro n h
  have hdual := resistance_le_m1 (valid_dual h)
  rw [dual_resistance h] at hdual
  unfold conductanceSum m1 at *
  exact hdual

/-- The conductance bound restated without reciprocals on
the left: resistance is at least the reciprocal of total
leaf conductance. -/
theorem inv_conductanceSum_le_resistance {n : Network} (h : Valid n) :
    1 / conductanceSum n ≤ resistance n := by
  have hbound := one_div_resistance_le_conductanceSum h
  have hR := resistance_pos h
  have hC := conductanceSum_pos h
  by_cases hle : 1 / conductanceSum n ≤ resistance n
  · exact hle
  · exfalso
    have hlt : resistance n < 1 / conductanceSum n := by grind
    have hinv := inv_le_inv_of_le hR
      (one_div_pos hC) (by grind)
    rw [one_div_one_div (by grind : conductanceSum n ≠ 0)]
      at hinv
    grind

/-- A parallel top node makes the resistance bound strict:
`R (parallel a b) < m1 (parallel a b)`. -/
theorem resistance_parallel_lt_m1 {a b : Network} (h : Valid (.parallel a b)) :
    resistance (.parallel a b) < m1 (.parallel a b) := by
  have ha := resistance_le_m1 h.1
  have hlt := resistance_parallel_lt_left h
  have hm := m1_pos h.2
  simp only [m1, moment_parallel]
  unfold m1 at ha hm
  grind

/-- A series top node makes the conductance bound strict. -/
theorem one_div_resistance_series_lt {a b : Network} (h : Valid (.series a b)) :
    1 / resistance (.series a b)
      < conductanceSum (.series a b) := by
  have hdual : Valid (.parallel (dual a) (dual b)) := ⟨valid_dual h.1, valid_dual h.2⟩
  have hlt := resistance_parallel_lt_m1 hdual
  simp only [resistance_parallel, m1, moment_parallel] at hlt
  rw [dual_resistance h.1, dual_resistance h.2] at hlt
  have hR := resistance_pos h
  have hpar : par (1 / resistance a) (1 / resistance b)
      = 1 / resistance (.series a b) := by
    simp only [resistance_series]
    have ha := resistance_pos h.1
    have hb := resistance_pos h.2
    unfold par
    have h1 : resistance a ≠ 0 := by grind
    have h2 : resistance b ≠ 0 := by grind
    have h3 : resistance a + resistance b ≠ 0 := by grind
    have h4 : 1 / resistance a + 1 / resistance b ≠ 0 := by
      have hpos : 0 < 1 / resistance a + 1 / resistance b := by
        have hp1 := one_div_pos ha
        have hp2 := one_div_pos hb
        grind
      grind
    grind
  rw [hpar] at hlt
  unfold conductanceSum
  simp only [dual_series, moment_parallel]
  exact hlt

/-! ## Equal chains: the attainment witnesses -/

theorem valid_seriesChain {r : Rat} (hr : 0 < r) : ∀ k : Nat, Valid (seriesChain k r)
  | 0 => hr
  | k + 1 => ⟨valid_seriesChain hr k, hr⟩

theorem valid_parallelChain {r : Rat} (hr : 0 < r) : ∀ k : Nat, Valid (parallelChain k r)
  | 0 => hr
  | k + 1 => ⟨valid_parallelChain hr k, hr⟩

theorem leafCount_seriesChain (r : Rat) : ∀ k : Nat, leafCount (seriesChain k r) = k + 1
  | 0 => rfl
  | k + 1 => by
      have ih := leafCount_seriesChain r k
      simp only [seriesChain, leafCount_series, ih, leafCount_leaf]

theorem leafCount_parallelChain (r : Rat) : ∀ k : Nat, leafCount (parallelChain k r) = k + 1
  | 0 => rfl
  | k + 1 => by
      have ih := leafCount_parallelChain r k
      simp only [parallelChain, leafCount_parallel, ih, leafCount_leaf]

/-- Resistance of a series chain: `k + 1` copies of `r`
add. -/
theorem resistance_seriesChain (r : Rat) : ∀ k : Nat,
      resistance (seriesChain k r) = (k + 1 : Nat) * r
  | 0 => by simp [seriesChain, resistance_leaf]
  | k + 1 => by
      have ih := resistance_seriesChain r k
      simp only [seriesChain, resistance_series, ih, resistance_leaf]
      have hcast : ((k + 1 + 1 : Nat) : Rat)
          = ((k + 1 : Nat) : Rat) + 1 := by exact_mod_cast rfl
      rw [hcast]; grind

/-- Resistance of a parallel chain: `k + 1` copies of `r`
in parallel give `r / (k + 1)`. -/
theorem resistance_parallelChain {r : Rat} (hr : 0 < r) : ∀ k : Nat, resistance (parallelChain k r)
        = r / (k + 1 : Nat)
  | 0 => by simp only [parallelChain, resistance_leaf]; grind
  | k + 1 => by
      have ih := resistance_parallelChain hr k
      simp only [parallelChain, resistance_parallel, ih, resistance_leaf]
      unfold par
      have h1 : r ≠ 0 := by grind
      have h2 : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
      have h3 : ((k + 1 + 1 : Nat) : Rat) ≠ 0 := by grind
      have h4 : r / ((k + 1 : Nat) : Rat) + r ≠ 0 := by
        have hpos : 0 < r / ((k + 1 : Nat) : Rat) := div_pos_of_pos hr (by
            have hcast : (0 : Rat) < ((k + 1 : Nat) : Rat) := by
              exact_mod_cast Nat.succ_pos k
            grind)
        grind
      have hcast : ((k + 1 + 1 : Nat) : Rat)
          = ((k + 1 : Nat) : Rat) + 1 := by exact_mod_cast rfl
      rw [hcast]
      have h5 : ((k + 1 : Nat) : Rat) ≠ 0 := by
        have hcast2 : (0 : Rat) < ((k + 1 : Nat) : Rat) := by
          exact_mod_cast Nat.succ_pos k
        grind
      grind

/-- Every moment of a series chain is the count times the
leaf power. -/
theorem moment_seriesChain (k : Nat) (r : Rat) : ∀ j : Nat,
      moment k (seriesChain j r) = (j + 1 : Nat) * r ^ k
  | 0 => by simp [seriesChain, moment_leaf]
  | j + 1 => by
      have ih := moment_seriesChain k r j
      simp only [seriesChain, moment_series, ih, moment_leaf]
      have hcast : ((j + 1 + 1 : Nat) : Rat)
          = ((j + 1 : Nat) : Rat) + 1 := by exact_mod_cast rfl
      rw [hcast]; grind

/-- Every moment of a parallel chain is the same: moments
see only the leaf multiset. -/
theorem moment_parallelChain (k : Nat) (r : Rat) : ∀ j : Nat,
      moment k (parallelChain j r) = (j + 1 : Nat) * r ^ k
  | 0 => by simp [parallelChain, moment_leaf]
  | j + 1 => by
      have ih := moment_parallelChain k r j
      simp only [parallelChain, moment_parallel, ih, moment_leaf]
      have hcast : ((j + 1 + 1 : Nat) : Rat)
          = ((j + 1 : Nat) : Rat) + 1 := by exact_mod_cast rfl
      rw [hcast]; grind

/-- The dual of a series chain is a parallel chain of
reciprocals, at the level of resistance. -/
theorem resistance_dual_seriesChain {r : Rat} (hr : 0 < r) (k : Nat) :
    resistance (dual (seriesChain k r))
      = (1 / r) / (k + 1 : Nat) := by
  rw [dual_resistance (valid_seriesChain hr k), resistance_seriesChain]
  have h1 : r ≠ 0 := by grind
  have h2 : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
  grind

end

end LeanPool.SeriesParallelCompanion
