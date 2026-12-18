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

public import LeanPool.GeneralizedRiemannHypothesis.Statements
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.Bound

/-!
# Inputs for the explicit formula

`BridgeInput` separates the contour argument from its arithmetic application.
The analytic continuation, growth and nonvanishing conditions are imposed on an
entire function `E`. The pole term is recorded separately, with residue `ρ`.
-/

@[expose] public noncomputable section

open Complex
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosGRH

/-- `∑_{1 ≤ n ≤ y} a n`. -/
def psiSum (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n

/-- `ψ₁(y) = ∑_{1 ≤ n ≤ y} a n (y - n)`, which is `∫₀^y psiSum a`. -/
def psi1 (a : ℕ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, a n * ((y : ℂ) - n)

/-- Real-coefficient partial sums (monotonicity sandwich). -/
def psiR (b : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n

/-- Real-coefficient once-integrated sums. -/
def psi1R (b : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n * (y - n)

/-- The difference kernel `K(s) = ((x+h)^{s+1} - x^{s+1}) / (h s (s+1))`, which equals
`(1/h) ∫_x^{x+h} u^s / s du`. The difference is taken before the contour shift:
differencing after the shift only gives `x^{3/4}`. -/
def kernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

/-- The analytic input of the engine, with every constant uniform in the modulus.
`a` are the coefficients, `E` an entire function whose logarithmic derivative gives the Dirichlet
series of `a` up to a simple pole at `1` of residue `ρ`, nonvanishing on `re s > 1/2` (this field
is the only place GRH enters), with growth controlled by `M` (`M = 4N` for characters mod `N`)
and an absolute lower bound on the line `re s = 2` (the Borel–Carathéodory centres). -/
structure BridgeInput (a : ℕ → ℂ) (E : ℂ → ℂ) (ρ : ℂ) (M : ℝ) : Prop where
  coeff_le : ∀ n, ‖a n‖ ≤ Λ n
  differentiable : Differentiable ℂ E
  hasSum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (ρ / (s - 1) - logDeriv E s)
  ne_zero : ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0
  one_le_M : 1 ≤ M
  growth : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖E s‖ ≤ M * (1 + ‖s‖) ^ 2
  lower : ∀ t : ℝ, 1 / 4 ≤ ‖E (2 + t * I)‖

end ErdosGRH
