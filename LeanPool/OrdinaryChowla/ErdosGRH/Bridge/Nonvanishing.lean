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

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.LowerBound

/-!
# Where GRH enters, and the `BridgeInput` instance for Dirichlet characters

The only use of GRH in the whole bridge is `entireL χ s ≠ 0` for `re s > 1/2`.
`bridgeInput_entireL` takes that nonvanishing as a hypothesis, so the case `q = 1` can use
`ZetaNonvanishingRightOfHalf`. The general case uses `entireL_ne_zero_of_GRH`.
-/

@[expose] public noncomputable section

open Complex
open GRH (entireL)
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosGRH

/-- `ζ(s) ≠ 0` for `re s > 1/2`, `s ≠ 1`: the only input the `q = 1` pipeline needs. -/
def ZetaNonvanishingRightOfHalf : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- `hGRH 1 1 s hs (.inr hs1)` and `DirichletCharacter.LFunction_modOne_eq`. -/
theorem zetaNonvanishing_of_GRH (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ZetaNonvanishingRightOfHalf := by
  intro s hs hs1
  have := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (.inr hs1)
  rwa [DirichletCharacter.LFunction_modOne_eq] at this

/-- `q = 1`: `entireL 1 = (s - 1) ζ(s)` away from `1`. -/
theorem entireL_one_ne_zero_of_zeta (hζ : ZetaNonvanishingRightOfHalf) {s : ℂ}
    (hs : 1 / 2 < s.re) : entireL (1 : DirichletCharacter ℂ 1) s ≠ 0 := by
  rw [entireL, ite_eq_left rfl]
  obtain rfl | hs1 := eq_or_ne s 1
  · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    exact mul_ne_zero (sub_ne_zero.2 hs1) (hζ s hs hs1)

/-- The `BridgeInput` instance, uniform in `N`: `M = 4N`, `ρ = 1_{χ = 1}`. -/
theorem bridgeInput_entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hne : ∀ s : ℂ, 1 / 2 < s.re → entireL χ s ≠ 0) :
    BridgeInput (fun n : ℕ ↦ χ n * (Λ n : ℂ)) (entireL χ) (if χ = 1 then 1 else 0) (4 * N) where
  coeff_le n := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
  differentiable s := (GRH.analyticAt_entireL χ s).differentiableAt
  hasSum _ hs := by
    -- The two formulations use different decision procedures for the principal character.
    by_cases hχ : χ = 1 <;> simpa [hχ] using GRH.LSeriesHasSum_mul_vonMangoldt χ hs
  ne_zero := hne
  one_le_M := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    linarith
  growth _ hs := norm_entireL_le χ hs
  lower t := quarter_le_norm_entireL_two χ t

end ErdosGRH
