/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The conjugate and subcritical exponents (`assec#exponents`)

Subsection `assec`:
"We fix `2 < p < n` and let `p' := p/(p-1)`, `s* := n(p-1)/(n-1)`, so that `p - 1 < s* < p`."

The two exponents are literal formulas. As for the frozen truncation `PLaplace.trunc`, the
standing range `2 < p < n` enters as explicit hypotheses that restrict the definitions to the source
carrier and do not enter the formulas. The inequality `p - 1 < s* < p` is the third clause of the
display, stated as the characterization theorem `sStar_spec`
(`PLaplace.Paper.Intro.Assec.Exponents.Spec`).

The frozen surface writes these formulas inline (`p / (p - 1)` in `IsDMOPRenormalizedSolution`,
`(n: ℝ) / ((n: ℝ) - 1)` in the same file); the definitions below are reducible to them by
`rfl`.
-/

@[expose] public section

namespace PLaplace.Paper

/-- `assec#exponents`: the conjugate exponent `p' = p/(p-1)`, for `2 < p < n`. -/
noncomputable def conjExponent (n : ℕ) (p : ℝ) (_hp : 2 < p) (_hpn : p < n) : ℝ :=
  p / (p - 1)

/-- `assec#exponents`: the subcritical exponent `s* = n(p-1)/(n-1)`, for
`2 < p < n`. -/
noncomputable def sStar (n : ℕ) (p : ℝ) (_hp : 2 < p) (_hpn : p < n) : ℝ :=
  (n : ℝ) * (p - 1) / ((n : ℝ) - 1)

end PLaplace.Paper

end
