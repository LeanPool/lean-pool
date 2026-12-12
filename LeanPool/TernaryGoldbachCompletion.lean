/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/

module

public import LeanPool.TernaryGoldbachCompletion.CompletedGoldbach

/-!
# Completion of the ternary Goldbach formalization

Source: arxiv:1312.7748, url:https://github.com/elliotglazer/ternary-goldbach/tree/3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b
Authors: Elliot Glazer
Status: verified
Main declarations: `CompletedGoldbach.ternary_goldbach`,
  `SmallGoldbach.ProductPrefix564386325504.binaryGoldbachUpTo`
Tags: number-theory, goldbach-conjecture, certified-computation
MSC: 11P32, 11N05
-/

/-!
## Upstream attribution

Elliot Glazer directed the proof integration and computational checks.
The project reuses Charlie Reams's formalization of the conditional
large-number range and Levent Alpöge's compact RH and primitive Dirichlet
GRH proofs with Claude. Glazer's closure follows the conditional approach
of Deshouillers, Effinger, te Riele, and Zinoviev. Helfgott's theorem is the
reference for the final statement.

The closing arithmetic and prime-gap certificates in this port adapt
GoldbachLean, Copyright 2026 Steve Hubbard, under the Apache License,
Version 2.0. The source is pinned at
<https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250>.
The Lean Pool port changes imports, certificate verification and proofs.
-/
