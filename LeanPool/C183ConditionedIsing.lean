/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Equation14
public import LeanPool.C183ConditionedIsing.Theorem2

/-!
# Conditional Gaussian and unconditional Ising odds limits

Source: url:https://github.com/VanGogh7777/c183-lean/tree/e47149835e5889e89fb59ac812dbdcf1567619f6
Authors: Mark Gladden
Status: verified
Main declarations: `C183OddsResidualReview.actual_conditioned_strict_odds_gaussian`,
  `C183BiasTriangularReview.native_varying_bias_strict_gibbs_gaussian`,
  `C183RareStrictReview.native_strict_rare_gibbs_skellam`
Tags: statistical-mechanics, ising-model, probability
MSC: 60F05, 82B20
-/

/-!
## Registered scopes

[C183 Pass B2 manuscript](https://github.com/VanGogh7777/c183-lean/blob/54125a918915643a40ee2c2fb9d2cb948944ef40/paper/c183_pass_b2.pdf)

- Theorem 1, Eq. (14). [Pinned Lean source](https://github.com/VanGogh7777/c183-lean/tree/54125a918915643a40ee2c2fb9d2cb948944ef40) · [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000074&version=1)
- Theorem 2, Eqs. (27)–(30). [Pinned Lean source](https://github.com/VanGogh7777/c183-lean/tree/e47149835e5889e89fb59ac812dbdcf1567619f6/theorem-two) · [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000081&version=1)
-/
