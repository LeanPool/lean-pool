/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Proof
public import LeanPool.OrdinaryChowla.Minimax.Complete
public import LeanPool.OrdinaryChowla.Direct.Main
public import LeanPool.OrdinaryChowla.Ladder.ThetaGRH
public import LeanPool.OrdinaryChowla.Targets
public import LeanPool.OrdinaryChowla.Paper.Patterns
public import LeanPool.OrdinaryChowla.Paper.IntervalComparison
public import LeanPool.OrdinaryChowla.Paper.Criterion
public import LeanPool.OrdinaryChowla.Paper.Lengths
import LeanPool.GeneralizedRiemannHypothesis.Main

/-! # Ordinary Chowla correlations of all orders -/

public section
namespace Chowla

/-- The ordinary Chowla conjecture at all positive orders. The two prime
estimates use the same half-plane theorem for Dirichlet L-functions. -/
theorem shift_chowla : ShiftChowla :=
  Minimax.ordinary_of_native
    (Ladder.theta_of_grh GRH.LFunction_ne_zero_of_half_lt_re)
    (Terminal.terminal_estimate GRH.LFunction_ne_zero_of_half_lt_re)
    Minimax.all_comparisons Direct.exists_source Direct.exists_native_inverse

/-- The interval Gowers conclusion of Appendix A, simultaneously for every
sufficiently large length up to the starting scale. -/
theorem all_lengths : AllLengths :=
  shift_chowla.localUniformity.allLengths

/-- The interval-cut conclusion of Appendix A for the rational nilmanifold
models and complexity convention specified in `Chowla.Paper.Lengths`. -/
theorem nil_lengths : NilLengths :=
  all_lengths.nilLengths

end Chowla
