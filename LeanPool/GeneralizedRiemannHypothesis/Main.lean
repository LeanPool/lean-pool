/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Main

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! The Riemann hypothesis and its generalization to Dirichlet L-functions. -/

@[expose] public section

namespace GRH

/-- The Riemann Hypothesis. -/
theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh

/-- Nontrivial zeros of ζ lie on the critical line. -/
theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := riemannHypothesis

/-- Dirichlet L-functions are nonvanishing to the right of the critical line, away from the pole. -/
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh

/-- Dirichlet zeros in the open critical strip have real part one half. -/
theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh

/-- For primitive characters, Dirichlet zeros in the open strip lie on the critical line. -/
theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ LFunction_eq_zero_re N χ

end GRH
