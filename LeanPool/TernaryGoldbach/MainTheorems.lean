/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Helfgott.Main

/-!
# The ternary Goldbach theorem above the analytic cutoff

The explicit hypothesis is Platt's finite-height verification for primitive Dirichlet
characters. The cutoff is `10 ^ 27`.
-/

@[expose] public section

namespace TernaryGoldbach

/-- **Helfgott's theorem for large `n`**: every odd `n ≥ 10²⁷` is a sum of three primes, given
Platt's GRH verification. -/
theorem ternary_goldbach_large_of_hypotheses (hGRH : PlattGRH) :
    TernaryGoldbachFrom (10 ^ 27) :=
  Helfgott.ternaryGoldbachFrom hGRH

end TernaryGoldbach
