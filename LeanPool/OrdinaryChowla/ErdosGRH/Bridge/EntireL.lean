/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Defs
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Analytic.Landau.PolarLandau

/-! # Removing the pole of a Dirichlet L-function

We use the function `GRH.entireL` of Lean Pool's GRH project. Its value at the
principal pole is nonzero. Dividing by `s` for the principal character gives the
normalization needed for the uniform growth estimate.

The definition of `regularL` adapts `LFunctionGrowth.lean` in `lsernau/grh-lean`,
revision 72fead1, copyright (c) 2026 Anthropic, PBC, Apache-2.0.
-/

@[expose] public noncomputable section

open GRH (entireL)

namespace ErdosGRH

/-- The regularized function used to estimate growth on the right half-plane. -/
def regularL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  entireL χ s / if χ = 1 then s else 1

/-- After removal of the pole, nonvanishing holds throughout the open half-plane.

The case split adapts `New.entireL_ne_zero` from
`src/Lib/Analytic/EntireLFunction.lean` in `lsernau/grh-lean` at `72fead1`
(copyright 2026 Anthropic, PBC, Apache-2.0). The upstream bridge notice credits
the Mathlib authors for the underlying adaptation of
`DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁` in
`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean`.
Here the Dirichlet nonvanishing input extends the argument to `1 / 2 < s.re`. -/
theorem entireL_ne_zero_of_GRH (hGRH : GRH.DirichletLNonvanishingRightOfHalf) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | hs1 := eq_or_ne s 1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.2 hs1) (hGRH N 1 s hs (.inr hs1))
  · exact hGRH N χ s hs (.inl hχ)

end ErdosGRH
