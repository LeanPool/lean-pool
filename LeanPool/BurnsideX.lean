/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.BurnsideX.Infinitude

/-!
# Infinitude of free Burnside groups for odd exponents at least 491

Source: arxiv:2611.40101, url:https://arxiv.org/abs/2611.40101v1
Authors: Elias Judin, Stefano Rocca
Status: verified
Main declarations: `BurnsideX.freeBurnside_infinite`
Tags: group-theory, combinatorial-group-theory, free-groups, presented-groups
MSC: 20F05, 20F50
-/

/-!
## Upstream attribution

Elias Judin and Stefano Rocca developed BurnsideX and BurnsideART with OpenAI Codex.
Both repositories are distributed under the Apache License, Version 2.0.
This import adapts the module paths and proofs for Lean Pool.

- BurnsideX at commit `884ca9e678cb52047b6af8927bfd90dd3872b9ef` provides the
  proof for odd exponents at least 491.
- BurnsideART at commit `4b46cc1e97dfad15f906c1c1044987bfd13419aa` provides
  the supporting modules under `LeanPool.BurnsideX.ART`. It formalizes the
  method of Atkarskaya, Rips and Tent, whose theorem has cutoff 557.
-/
