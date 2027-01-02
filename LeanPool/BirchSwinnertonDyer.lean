/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM
public import LeanPool.BirchSwinnertonDyer.BSD.WeakBSD

/-!
# Birch and Swinnerton-Dyer rank conjecture over the rational numbers

Source: url:https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean
Authors: OpenAI
Status: verified
Main declarations: `WeierstrassCurve.Affine.Rat.weakBSD`, `OAI.NumberTheory.BSD.RADCOM.main`
Tags: elliptic-curves, birch-swinnerton-dyer, l-functions, mordell-weil-rank
MSC: 11G40, 11G05, 11F67
-/

/-
The proof and supporting library are derived from OpenAI's Apache-2.0
formalization in `openai/math`, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
The statement of `WeierstrassCurve.Affine.Rat.weakBSD` is adapted from Formal Conjectures.
Lean Pool modified the files for its Lean toolchain and public library.
-/
