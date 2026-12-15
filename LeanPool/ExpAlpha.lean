/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ThmA5b
public import LeanPool.ExpAlpha.ThmB2
public import LeanPool.ExpAlpha.ThmB3
public import LeanPool.ExpAlpha.ThmB4

/-!
# Rational approximations to exponentials of algebraic numbers

Source: url:https://github.com/gvconly/efunctions-lean/tree/fb06aa4171459cd7ba8cc5e76a6dcaf610cffa09
Authors: G. V. Chudnovsky
Status: verified
Main declarations: `ExpAlpha.theoremA`, `ExpAlpha.theoremA_cor`, `ExpAlpha.theoremA_trace_zero`,
  `ExpAlpha.theoremA_even`, `ExpAlpha.nA_eq_of_trace_ne_zero`, `ExpAlpha.nA_eq_finrank_Ekfun`
Tags: irrationality measures, exponential polynomials, Diophantine approximation
MSC: 11J82, 11J91
-/
