/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MainTheorems

/-!
# The analytic range of Helfgott’s ternary Goldbach theorem

Source: arxiv:1501.05438, url:https://github.com/calr3/ternary-goldbach/tree/23b2d68ca344203d4384e0aff7affa4ec034bef9
Authors: Charlie Reams, Harald Andrés Helfgott
Status: verified
Main declarations: `TernaryGoldbach.ternary_goldbach_large_of_hypotheses`
Tags: additive-number-theory, circle-method, goldbach-conjecture
MSC: 11P32, 11P55
-/

/-!
## Upstream notice

Ternary Goldbach in Lean 4
Copyright 2026 Charlie Reams

A formalization of H. A. Helfgott's proof of the ternary Goldbach conjecture
(H. A. Helfgott, "The ternary Goldbach problem", arXiv:1501.05438).
Canonical repository: https://github.com/calr3/ternary-goldbach

TernaryGoldbach/Prelim/PNTMertens.lean is derived from the PrimeNumberTheoremAnd
project (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), licensed under
the Apache License 2.0.
-/
