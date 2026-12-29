/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.EllipticCurveModularity.Main

/-!
# Modularity of elliptic curves over the rational numbers

Source: url:https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/LT/Coda.lean
Authors: OpenAI
Status: verified
Main declarations: `OAI.NumberTheory.RankCircuits.LT.modularity`,
  `OAI.NumberTheory.RankCircuits.completion_exists`
Tags: elliptic-curves, modular-forms, modularity-theorem, l-functions
MSC: 11F11, 11G05, 11G40
-/

/-
The proof and supporting library are derived from OpenAI's Apache-2.0
formalization in `openai/math`, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Lean Pool modified the files for its Lean toolchain and public library.
-/
