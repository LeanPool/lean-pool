/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open C19Goldstone C19Jeans C19Bogoliubov Filter Set
open scoped Topology

/-- Two distinct live phase branches on one prepared occupied orbit. -/
public theorem problem_two_classical_phase_branches :
    ∃ slow fast,
      PhaseBranch (64 / 1000) (65 / 1000) slow ∧
      PhaseBranch (2486 / 1000) (2487 / 1000) fast :=
  C19Goldstone.two_classical_phase_branches

/-- Every real root of the four-row determinant has a unit native multiplier. -/
public theorem problem_all_real_temporal_roots_unit :
    ∀ {k d : ℝ}, 0 < k → k < 48 → determinant seed k d = 0 →
      MultiplierLaw d (unitMultiplier d) ∧
      Complex.normSq (unitMultiplier d) = 1 :=
  C19Goldstone.all_real_temporal_roots_unit

/-- The periodic cycle grows in native cells. -/
public theorem problem_periodic_cycle_cells_diverge :
    Tendsto (fun n => 2 * Real.pi / pitch n) atTop atTop :=
  C19Goldstone.periodic_cycle_cells_diverge
