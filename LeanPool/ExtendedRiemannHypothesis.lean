/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.ExtendedRiemannHypothesis.FormalConjectures

/-!
# The extended Riemann hypothesis for Dedekind zeta functions

Source: url:https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean
Authors: OpenAI
Status: verified
Main declarations: `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`,
  `OAI.NumberTheory.ERH.extended_riemann_hypothesis`,
  `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`,
  `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction`
Tags: number-fields, dedekind-zeta, hecke-l-functions, artin-l-functions, riemann-hypothesis
MSC: 11M41, 11R42, 11R39
-/

/-
The proof and supporting library are derived from OpenAI's Apache-2.0
formalization in `openai/math`, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Lean Pool modified the files for its Lean toolchain and public library.
-/
