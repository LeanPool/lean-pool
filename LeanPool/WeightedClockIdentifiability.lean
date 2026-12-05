/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.Headline.Solution
public import LeanPool.WeightedClockIdentifiability.SolutionK4
public import LeanPool.WeightedClockIdentifiability.SolutionPrime31

/-!
# Fixed-table identification of hidden cycle affinities

Source: url:https://github.com/VanGogh7777/c109-lean/tree/7bded6acd3a588b144c9ffa919545f0a32b74b77
Authors: Mark Gladden
Status: verified
Main declarations: `C109Palomar.generic_fixed_table_identification`,
  `C109VenueK4.ordinary_generic_identification`, `C109VenueK4.weighted_generic_identification`,
  `C109VenuePrime31.compatible_PRIME31_unique23`
Tags: inverse-problems, matrix-analysis, algebraic-identifiability
MSC: 60J27, 93B30
-/

/-!
## Registered scopes

[C109 v0.4 manuscript](https://github.com/VanGogh7777/c109-lean/blob/7bded6acd3a588b144c9ffa919545f0a32b74b77/headline/paper/c109_manuscript_v0_4_finaldraft.pdf)

- Theorem 1. [Pinned Lean source](https://github.com/VanGogh7777/c109-lean/tree/7bded6acd3a588b144c9ffa919545f0a32b74b77/headline) · [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000080&version=1)
- K4 and PRIME31. [Pinned Lean source](https://github.com/VanGogh7777/c109-lean/tree/bae50e40cbde63b547d846a51bae681cded33f03/finite) · [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000034&version=1)
-/
