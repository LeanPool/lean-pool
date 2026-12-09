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

The cutoff is `10 ^ 27`. The explicit hypothesis uses Platt's Theorem 7.1 for
primitive Dirichlet L-functions at conductors greater than one and his separate
zeta verification in Theorem 5.1 for conductor one.
[Dirichlet verification](https://arxiv.org/pdf/1305.3087#page=14) ·
[Zeta verification](https://doi.org/10.1090/mcom/3198)
-/

@[expose] public section

namespace TernaryGoldbach

/-- **Helfgott's theorem for large `n`**: every odd `n ≥ 10²⁷` is a sum of three primes, given
Platt's GRH verification. -/
theorem ternary_goldbach_large_of_hypotheses (hGRH : PlattGRH) :
    TernaryGoldbachFrom (10 ^ 27) :=
  Helfgott.ternaryGoldbachFrom hGRH

end TernaryGoldbach
