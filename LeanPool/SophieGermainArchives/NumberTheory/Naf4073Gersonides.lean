/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.SophieGermainArchives.Algebra.BigOperators.Naf4073PowerSums
public import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ExponentialEquation.LeviBenGershon

/-!
# NAF 4073: Lagrange's formula is the only one of its kind

Adapted from `Germain/NumberTheory/Naf4073Gersonides.lean` of
https://github.com/Commutator-IO/GermainArchivesProofs
at commit `a628a4f` (Apache-2.0, same author); the same proofs are under CC0 in
https://github.com/Commutator-IO/germain-project.

If `S_p = T_n^q` for every `n`, then `(p, q) = (1, 1)` or `(3, 2)`: already `n = 2` gives
`2^p + 1 = 3^q`, whose only solutions are those, by Levi ben Gershon's theorem (1343), which
comes from Tau Ceti.

## Main results

* `gersonides`: `2^p + 1 = 3^q`, `p, q ≥ 1`, only for `(1, 1)` and `(3, 2)`.
* `lagrange_unique`.
-/

@[expose] public section

namespace LeanPool.SophieGermainArchives.Naf4073

open Finset

/-- Levi ben Gershon (1343): `2^p + 1 = 3^q` with `p, q ≥ 1` only for `(1, 1)` and `(3, 2)`. -/
theorem gersonides (p q : ℕ) (_ : 1 ≤ p) (_ : 1 ≤ q) (h : 2 ^ p + 1 = 3 ^ q) :
    (p = 1 ∧ q = 1) ∨ (p = 3 ∧ q = 2) :=
  TauCeti.two_pow_add_one_eq_three_pow_iff.1 h

/-- If `S_p = T^q` for every `n`, with `p, q ≥ 1`, then `(p, q) = (1, 1)` or `(3, 2)`:
`n = 2` gives `1 + 2^p = 3^q`. Both cases occur (`S_one`, `S_three`). -/
theorem lagrange_unique (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (h : ∀ n, S p n = T n ^ q) :
    (p = 1 ∧ q = 1) ∨ (p = 3 ∧ q = 2) := by
  have hS : S p 2 = 2 ^ p + 1 := by
    simp [S, sum_range_succ, zero_pow (by omega : p ≠ 0)]
    ring
  exact gersonides p q hp hq (by rw [← hS, h 2]; rfl)

end LeanPool.SophieGermainArchives.Naf4073
