/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.EllipticCurveRiemannHypothesis.Main

/-!
# Riemann hypothesis for elliptic curves over the rational numbers

Source: url:https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/EllipticRank/Main.lean
Authors: OpenAI
Status: verified
Main declarations: `OAI.NumberTheory.EllipticRank.riemann_hypothesis`,
  `OAI.NumberTheory.EllipticRank.pointRank_le_analyticOrder`
Tags: elliptic-curves, riemann-hypothesis, l-functions, birch-swinnerton-dyer
MSC: 11G40, 11M26, 11G05
-/

/-
The proof and supporting library are derived from OpenAI's Apache-2.0
formalization in `openai/math`, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
Lean Pool modified the files for its Lean toolchain and public library.
-/
