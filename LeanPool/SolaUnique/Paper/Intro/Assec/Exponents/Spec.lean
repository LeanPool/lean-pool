/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The subcritical exponent lies in `(p - 1, p)`

This file proves the characterization theorem of
`assec#exponents`: for `2 < p < n`, the subcritical exponent `s* = n(p-1)/(n-1)` satisfies
`p - 1 < s* < p`. Since `n - 1 > 0`, both inequalities follow by clearing the denominator: the
left one reduces to `0 < p - 1`, the right one to `p < n`.
-/

public section

namespace PLaplace.Paper

/-- `assec#exponents`: `p - 1 < s* < p`. -/
theorem sStar_spec (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) :
    p - 1 < sStar n p hp hpn ∧ sStar n p hp hpn < p := by
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  unfold sStar
  constructor
  · rw [lt_div_iff₀ hn1]
    nlinarith
  · rw [div_lt_iff₀ hn1]
    nlinarith

end PLaplace.Paper

end
