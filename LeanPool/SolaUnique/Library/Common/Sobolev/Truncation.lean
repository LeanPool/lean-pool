/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Lattice

/-!
# Bounds and continuity of scalar truncations
-/

public section

namespace PLaplace

section

open Filter Topology Set
variable {n : ℕ}

/-- `|T_k t| ≤ |t|`. -/
theorem abs_trunc_le (k : ℝ) (hk : 0 < k) (t : ℝ) : |trunc k hk t| ≤ |t| := by
  change |max (-k) (min t k)| ≤ |t|
  exact abs_le.2 ⟨le_max_of_le_right (le_min (neg_abs_le t) (by linarith [abs_nonneg t])),
    max_le (by linarith [abs_nonneg t]) ((min_le_left _ _).trans (le_abs_self t))⟩

/-- `|T_k t| ≤ k`. -/
theorem abs_trunc_le_height (k : ℝ) (hk : 0 < k) (t : ℝ) : |trunc k hk t| ≤ k := by
  change |max (-k) (min t k)| ≤ k
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

end

section

open Filter Topology

/-- `|T_k t| ≤ |t|` and `|T_k t| ≤ k`. -/
theorem abs_trunc_le_both (k : ℝ) (hk : 0 < k) (t : ℝ) :
    |trunc k hk t| ≤ |t| ∧ |trunc k hk t| ≤ k :=
  ⟨abs_trunc_le k hk t, abs_trunc_le_height k hk t⟩

end

section

open Filter Topology Set
variable {n : ℕ}

/-- The truncation is continuous. -/
theorem continuous_trunc (k : ℝ) (hk : 0 < k) : Continuous (trunc k hk) :=
  show Continuous fun t : ℝ => max (-k) (min t k) from
    continuous_const.max (continuous_id.min continuous_const)

end

end PLaplace

end
